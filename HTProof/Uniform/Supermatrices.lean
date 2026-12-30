module

public import HTProof.Uniform.AddedLetters
public import HTProof.Uniform.SuperSigns
public import HTProof.Uniform.WordMaps

/-!
# Supermatrices

Layer F, for statement M7 of `SPEC.md`, section 8. Let `B` be a finite set of types of indices, each of them even or
odd, `ϖ β`, and let `r : B → A`. For `𝔤𝔩(N|M)` the set `A` has one element, and `B` has an even and an odd one. Every
field `φ_i` is divided into the blocks `φ_i^(β γ)` with `r β = src i` and `r γ = tgt i`. These are the elements
`(i, β, γ)` of `Entry q r`, and their parity is that of `φ_i` plus `ϖ β + ϖ γ`.

* `G.supermatrices q r ϖ` is the free theory of the blocks, with the pairing of the supertrace of a product of two
  matrices. The types of a block are `β` and `γ` (`superTypes`).
* `supertrace e w` is the supertrace of a word `w`, as a combination of words in the blocks: the sum over the types
  `β₁, …, β_k` of the indices of the words with the blocks `φ_(i s)^(β s, β (s+1))`, with the sign
  `(-1)^(ϖ β₁ (|w| + 1))`. The names of the blocks in a theory are given by `e : SuperNames`, since on a defect they are
  written in another way.
* `superClass e` is the linear map on interactions which maps every product of closed words to the product of the
  supertraces (`superClass_words`). For letters with a permutation it is a sum over the types of the indices with the
  signs `traceSign` (`superClass_trace`).
* `superCoeff r ϖ` maps `ν_a` to the sum of the `(-1)^(ϖ β) ν_β` over the `β` with `r β = a`. For `𝔤𝔩(N|M)` this is the
  difference of the two variables.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul TensorProduct
open Strings.Lines (Typed)
open scoped Classical

variable {ι ν A B : Type} {q : Types ι A} {r : B → A} {H T : ℕ}

/-! ## The theory of the blocks -/

/-- **The parity of a block** `φ_i^(β γ)`: that of `φ_i` plus those of the two types. -/
def blockOdd (ϖ : B → Bool) (odd : ι → Bool) (x : Entry q r) : Bool :=
  xor (ϖ x.1.2.1) (xor (ϖ x.1.2.2) (odd x.1.1))

theorem blockOdd_bit (ϖ : B → Bool) (odd : ι → Bool) (x : Entry q r) : parityBit (blockOdd ϖ odd x) =
    parityBit (ϖ x.1.2.1) + (parityBit (ϖ x.1.2.2) + parityBit (odd x.1.1)) := by
  rw [blockOdd, parityBit_xor, parityBit_xor]

variable (q r) in
/-- **The types of the blocks.** The rows of `φ_i^(β γ)` have the type `β` and its columns the type `γ`. -/
def superTypes : Types (Entry q r) B := ⟨fun x => x.1.2.1, fun x => x.1.2.2⟩

/-- **The sign in the pairing of two blocks** `φ_i^(β γ)` and `φ_j^(γ β)`: `(-1)^((|φ_i| + |φ_j|) ϖ β + ϖ γ)`. -/
def blockSign (ϖ : B → Bool) (odd : ι → Bool) (x y : Entry q r) : ℂ :=
  paritySign ((parityBit (odd x.1.1) + parityBit (odd y.1.1)) * parityBit (ϖ x.1.2.1) + parityBit (ϖ x.1.2.2))

theorem exchange_bits (odd : ι → Bool) (i j : ι) :
    exchange odd i j = paritySign (parityBit (odd i) * parityBit (odd j)) := by
  unfold exchange
  cases odd i <;> cases odd j <;> simp [parityBit, paritySign]

variable (q r) in
/-- **The free theory of the blocks**, with the pairing of the supertrace. The blocks `φ_i^(β γ)` and `φ_j^(γ β)` have
the pairing of `φ_i` and `φ_j` with the sign `blockSign`, and the other blocks are not paired. -/
def _root_.HTProof.Pairing.Operator.PairingData.supermatrices (G : PairingData ι H T) (ϖ : B → Bool) :
    PairingData (Entry q r) H T where
  odd := blockOdd ϖ G.odd
  pair x y := if x.1.2.1 = y.1.2.2 ∧ x.1.2.2 = y.1.2.1 then blockSign ϖ G.odd x y * G.pair x.1.1 y.1.1 else 0
  parity x y h := by
    by_cases h1 : x.1.2.1 = y.1.2.2 ∧ x.1.2.2 = y.1.2.1
    swap
    · exact absurd (ite_eq_right h1) h
    rw [ite_eq_left h1] at h
    rw [← G.parity _ _ (right_ne_zero_of_mul h), ← paritySign_cast, ← paritySign_cast, Nat.cast_add, Nat.cast_add,
      parityBit_toNat, parityBit_toNat, parityBit_toNat, parityBit_toNat, blockOdd_bit, blockOdd_bit, h1.1, h1.2]
    refine congrArg paritySign ?_
    linear_combination (parityBit (ϖ y.1.2.2) + parityBit (ϖ y.1.2.1)) * CharTwo.two_eq_zero (R := ZMod 2)

variable (ϖ : B → Bool) {G : PairingData ι H T}

/-- The pairing of the blocks has the same symmetry as that of the fields. -/
theorem super_compatible (hG : G.fields.Compatible) : (G.supermatrices q r ϖ).fields.Compatible := by
  intro x y
  change (if y.1.2.1 = x.1.2.2 ∧ y.1.2.2 = x.1.2.1 then blockSign ϖ G.odd y x * G.pair y.1.1 x.1.1 else 0) =
    (-1 : ℂ) ^ (H + T) * exchange (blockOdd ϖ G.odd) x y *
      if x.1.2.1 = y.1.2.2 ∧ x.1.2.2 = y.1.2.1 then blockSign ϖ G.odd x y * G.pair x.1.1 y.1.1 else 0
  by_cases h : x.1.2.1 = y.1.2.2 ∧ x.1.2.2 = y.1.2.1
  · rw [ite_eq_left h, ite_eq_left ⟨h.2.symm, h.1.symm⟩]
    have h1 : G.pair y.1.1 x.1.1 = (-1 : ℂ) ^ (H + T) * exchange G.odd x.1.1 y.1.1 * G.pair x.1.1 y.1.1 :=
      hG x.1.1 y.1.1
    have h2 : blockSign ϖ G.odd y x * exchange G.odd x.1.1 y.1.1 =
        exchange (blockOdd ϖ G.odd) x y * blockSign ϖ G.odd x y := by
      rw [exchange_bits, exchange_bits, blockSign, blockSign, blockOdd_bit, blockOdd_bit, ← paritySign_add,
        ← paritySign_add, h.1, h.2]
      refine congrArg paritySign ?_
      generalize parityBit (ϖ y.1.2.1) = a, parityBit (ϖ y.1.2.2) = b, parityBit (G.odd x.1.1) = c,
        parityBit (G.odd y.1.1) = d
      revert a b c d
      decide
    rw [h1]
    linear_combination (-1 : ℂ) ^ (H + T) * G.pair x.1.1 y.1.1 * h2
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.symm, h'.1.symm⟩, mul_zero]

/-- Only blocks with opposite types are paired. -/
theorem super_opposite : Opposite (superTypes q r) (G.supermatrices q r ϖ) := fun x y h => by
  by_contra h1
  exact h (ite_eq_right h1)

/-! ## The signs and the names of the blocks -/

/-- **The sign of the supertraces** of the words along the cycles of `π`, for the blocks `x s` of the letters. -/
def traceSign (odd : ι → Bool) {k : ℕ} (π : Perm (Fin k)) (x : Fin k → Entry q r) : ℂ :=
  superSign (fun s => parityBit (odd (x s).1.1)) (fun s => parityBit (ϖ (x s).1.2.1)) π

variable (q r) in
/-- **Names of the blocks** in a theory with the fields `ν`, which have the types `q'`. -/
structure SuperNames (odd : ι → Bool) (o : ν → Bool) (q' : Types ν B) where
  /-- The name of a block. -/
  name : Entry q r → ν
  /-- The name has the parity of the block. -/
  odd_eq : ∀ x, o (name x) = blockOdd ϖ odd x
  /-- The types of the name are those of the block. -/
  src_eq : ∀ x, q'.src (name x) = x.1.2.1
  /-- The types of the name are those of the block. -/
  tgt_eq : ∀ x, q'.tgt (name x) = x.1.2.2

/-- Every block is its own name. -/
def SuperNames.blocks (odd : ι → Bool) : SuperNames q r ϖ odd (blockOdd ϖ odd) (superTypes q r) :=
  ⟨id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- In the theory of the blocks every block is its own name. -/
abbrev SuperNames.self (G : PairingData ι H T) :
    SuperNames q r ϖ G.odd (G.supermatrices q r ϖ).odd (superTypes q r) := SuperNames.blocks ϖ G.odd

variable {ϖ} {odd : ι → Bool} {o : ν → Bool} {q' : Types ν B} (e : SuperNames q r ϖ odd o q')

/-- **The blocks of the letters** `φ_(i s)` for given types `p` of the indices: the block `φ_(i s)^(p s, p (π s))`,
where `π s` is the next letter of the word. -/
def blockList {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k))
    (p : {p : Fin k → B // ∀ s, r (p s) = q.src (i s) ∧ r (p (π s)) = q.tgt (i s)}) (s : Fin k) : Entry q r :=
  ⟨(i s, p.1 s, p.1 (π s)), p.2 s⟩

section List

variable {k : ℕ} (i : Fin k → ι) (π : Perm (Fin k))
  (p : {p : Fin k → B // ∀ s, r (p s) = q.src (i s) ∧ r (p (π s)) = q.tgt (i s)})

theorem traceSum_blocks [Fintype B] {M : Type*} [AddCommMonoid M] (Φ : (Fin k → Entry q r) → M) :
    traceSum i π Φ = ∑ p, Φ (blockList i π p) := rfl

/-- The blocks of the letters of a product of words are again closed words. -/
theorem SuperNames.closed : q'.Closed (e.name ∘ blockList i π p) π := fun s =>
  (e.tgt_eq (blockList i π p s)).trans (e.src_eq (blockList i π p (π s))).symm

/-- The odd letters among the blocks. -/
theorem SuperNames.oddPlaces : Pairing.oddPlaces o (e.name ∘ blockList i π p) =
    oddSet (entryBits (fun s => parityBit (odd (i s))) (fun s => parityBit (ϖ (p.1 s))) π) := by
  refine Finset.filter_congr fun s _ => ?_
  rw [Function.comp_apply, e.odd_eq, ← parityBit_eq_one, blockOdd_bit]
  change _ ↔ parityBit (odd (i s)) + (parityBit (ϖ (p.1 s)) + parityBit (ϖ (p.1 (π s)))) = 1
  rw [← add_assoc, add_comm (parityBit (odd (i s)))]
  rfl

theorem traceSign_blocks : traceSign ϖ odd π (blockList i π p) =
    superSign (fun s => parityBit (odd (i s))) (fun s => parityBit (ϖ (p.1 s))) π := rfl

end List

/-! ## The map on words -/

section Words

variable [Fintype B] {k k' : ℕ} (i : Fin k → ι) (π : Perm (Fin k))

/-- **The supertraces of the words along a permutation**: the sum over all types of the indices of the words in the
blocks, with the sign of the supertraces. -/
def superTraces : Jets (Fin k) H →ₗ[ℂ] Words o H :=
  ∑ p, traceSign (q := q) (r := r) ϖ odd π (blockList i π p) • traces o H (e.name ∘ blockList i π p) π

theorem superTraces_apply (P : Jets (Fin k) H) : superTraces e i π P =
    traceSum i π fun x : Fin k → Entry q r => traceSign ϖ odd π x • traces o H (e.name ∘ x) π P := by
  rw [superTraces, LinearMap.sum_apply]
  rfl

/-- The total derivatives. -/
theorem superTraces_total (P : Jets (Fin k) H) (a : Fin H) :
    superTraces e i π (total a * P) = derivative o a (superTraces e i π P) := by
  rw [superTraces_apply, superTraces_apply, traceSum_blocks, traceSum_blocks, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [traces_total, map_smul]

/-- **The letters in another order.** -/
theorem superTraces_renumber (ρ : Fin k ≃ Fin k') (P : Jets (Fin k) H) :
    superTraces e (i ∘ ρ.symm) (ρ.permCongr π) (MvPolynomial.rename (Prod.map ρ id) P) =
      letterSign (oddPlaces odd i) ρ • superTraces e i π P := by
  rw [superTraces_apply, superTraces_apply, traceSum_blocks, traceSum_blocks, Finset.smul_sum]
  refine (Fintype.sum_equiv ((Equiv.arrowCongr ρ (Equiv.refl B)).subtypeEquiv fun p => ?_) _ _ fun p => ?_).symm
  · constructor
    · intro h s
      have h1 := h (ρ.symm s)
      simpa [Equiv.permCongr_apply] using h1
    · intro h s
      have h1 := h (ρ s)
      simpa [Equiv.permCongr_apply] using h1
  · let p' := ((Equiv.arrowCongr ρ (Equiv.refl B)).subtypeEquiv (q := fun p' : Fin k' → B =>
      ∀ s, r (p' s) = q.src ((i ∘ ρ.symm) s) ∧ r (p' (ρ.permCongr π s)) = q.tgt ((i ∘ ρ.symm) s)) fun _ => by
        constructor
        · intro h s
          have h1 := h (ρ.symm s)
          simpa [Equiv.permCongr_apply] using h1
        · intro h s
          have h1 := h (ρ s)
          simpa [Equiv.permCongr_apply] using h1) p
    change _ = traceSign ϖ odd (ρ.permCongr π) (blockList (i ∘ ρ.symm) (ρ.permCongr π) p') •
      traces o H (e.name ∘ blockList (i ∘ ρ.symm) (ρ.permCongr π) p') _ _
    have h1 := superSign_renumber (fun s => parityBit (odd (i s))) (fun s => parityBit (ϖ (p.1 s))) π ρ
    rw [oddSet_bit, ← e.oddPlaces i π p] at h1
    have h2 : e.name ∘ blockList (i ∘ ρ.symm) (ρ.permCongr π) p' = (e.name ∘ blockList i π p) ∘ ρ.symm :=
      funext fun s => by
        refine congrArg e.name (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
        exact congrArg p.1 (by rw [Equiv.permCongr_apply, Equiv.symm_apply_apply])
    have h3 : traceSign ϖ odd (ρ.permCongr π) (blockList (i ∘ ρ.symm) (ρ.permCongr π) p') = _ := h1
    rw [h2, h3, traces_renumber, smul_smul, smul_smul, traceSign_blocks]
    refine congrArg (· • _) ?_
    have h4 := letterSign_sq (Pairing.oddPlaces o (e.name ∘ blockList i π p)) ρ
    linear_combination -(letterSign (oddPlaces odd i) ρ * superSign (fun s => parityBit (odd (i s)))
      (fun s => parityBit (ϖ (p.1 s))) π) * h4

/-- **Two lists of words one after the other.** -/
theorem superTraces_sideBySide {m : ℕ} (i : Fin (k + m) → ι) (σ : Perm (Fin k)) (π : Perm (Fin m))
    (P : Jets (Fin k) H) (Q : Jets (Fin m) H) : superTraces e i (sideBySide σ π)
      (MvPolynomial.rename (Prod.map (Fin.castAdd m) id) P * MvPolynomial.rename (Prod.map (Fin.natAdd k) id) Q) =
        superTraces e (i ∘ Fin.castAdd m) σ P * superTraces e (i ∘ Fin.natAdd k) π Q := by
  simp only [superTraces_apply, traceSum_blocks]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  have h1 (p : Fin (k + m) → B) : (∀ s, r (p s) = q.src (i s) ∧ r (p (sideBySide σ π s)) = q.tgt (i s)) ↔
      (∀ s, r ((p ∘ Fin.castAdd m) s) = q.src ((i ∘ Fin.castAdd m) s) ∧
        r ((p ∘ Fin.castAdd m) (σ s)) = q.tgt ((i ∘ Fin.castAdd m) s)) ∧
      ∀ s, r ((p ∘ Fin.natAdd k) s) = q.src ((i ∘ Fin.natAdd k) s) ∧
        r ((p ∘ Fin.natAdd k) (π s)) = q.tgt ((i ∘ Fin.natAdd k) s) := by
    rw [Fin.forall_fin_add]
    simp only [sideBySide_left, sideBySide_right, Function.comp_apply]
  let u : {p : Fin (k + m) → B // ∀ s, r (p s) = q.src (i s) ∧ r (p (sideBySide σ π s)) = q.tgt (i s)} ≃
      {p : Fin k → B // ∀ s, r (p s) = q.src ((i ∘ Fin.castAdd m) s) ∧ r (p (σ s)) = q.tgt ((i ∘ Fin.castAdd m) s)} ×
        {p : Fin m → B // ∀ s, r (p s) = q.src ((i ∘ Fin.natAdd k) s) ∧
          r (p (π s)) = q.tgt ((i ∘ Fin.natAdd k) s)} :=
    ⟨fun p => (⟨p.1 ∘ Fin.castAdd m, ((h1 p.1).mp p.2).1⟩, ⟨p.1 ∘ Fin.natAdd k, ((h1 p.1).mp p.2).2⟩),
      fun p => ⟨Fin.append p.1.1 p.2.1, (h1 _).mpr ⟨by simpa using p.1.2, by simpa using p.2.2⟩⟩, fun p => by
        refine Subtype.ext (funext fun s => ?_)
        induction s using Fin.addCases with
        | left s => simp
        | right s => simp, fun p => by
        refine Prod.ext (Subtype.ext (funext fun s => ?_)) (Subtype.ext (funext fun s => ?_)) <;> simp⟩
  refine Fintype.sum_equiv u _ _ fun p => ?_
  have h2 : e.name ∘ blockList (i ∘ Fin.castAdd m) σ (u p).1 =
      (e.name ∘ blockList i (sideBySide σ π) p) ∘ Fin.castAdd m := funext fun s => by
    refine congrArg e.name (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
    exact congrArg p.1 (sideBySide_left σ π s).symm
  have h3 : e.name ∘ blockList (i ∘ Fin.natAdd k) π (u p).2 =
      (e.name ∘ blockList i (sideBySide σ π) p) ∘ Fin.natAdd k := funext fun s => by
    refine congrArg e.name (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
    exact congrArg p.1 (sideBySide_right σ π s).symm
  rw [h2, h3, traces_sideBySide, smul_mul_smul_comm]
  exact congrArg (· • _) (superSign_sideBySide _ _ σ π)

end Words

/-! ## The map on interactions -/

section Class

variable [Fintype B]

variable (H) in
theorem superClass_exists : ∃ L : Classes odd H →ₗ[ℂ] Classes o H, ∀ X : TraceWord q H,
    L (X.class' odd) = wordClass o H (superTraces e X.label X.next (tensorJets X.jet)) :=
  exists_classMap (fun _ i π => (wordClass o H).comp (superTraces e i π))
    (fun i π ρ P _ => by rw [LinearMap.comp_apply, superTraces_renumber, map_smul, LinearMap.comp_apply])
    fun i π a P _ => by rw [LinearMap.comp_apply, superTraces_total, wordClass_derivative]

variable (H) in
/-- **The map `S` of `SPEC.md` on the interactions.** It maps a product of closed words to the product of their
supertraces, see `superClass_words`. -/
def superClass : Classes odd H →ₗ[ℂ] Classes o H := (superClass_exists H e).choose

/-- The map on the words along a permutation. -/
theorem superClass_traces {k : ℕ} (hk : 0 < k) {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π)
    (P : Jets (Fin k) H) : superClass H e (wordClass odd H (traces odd H i π P)) =
      wordClass o H (superTraces e i π P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ, map_add, map_add]
  | monomial d z =>
    have h1 : MvPolynomial.monomial d z = z • tensorJets (separate d) := by
      rw [tensor_separate, ← map_smul, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, map_smul, map_smul, map_smul]
    exact congrArg (z • ·) ((superClass_exists H e).choose_spec ⟨⟨k, hk, i, separate d⟩, π, h⟩)

/-- **The map on the words along a permutation**, as a sum over the types of the indices. -/
theorem superClass_trace {k : ℕ} (hk : 0 < k) {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π)
    (K : JetClass k H) : superClass H e (traceClass odd H i π K) = traceSum i π fun x : Fin k → Entry q r =>
      traceSign ϖ odd π x • traceClass o H (e.name ∘ x) π K := by
  obtain ⟨P, rfl⟩ : ∃ P, jetClass k H P = K := Submodule.mkQ_surjective _ K
  rw [traceClass_apply, superClass_traces e hk h, superTraces_apply, traceSum_blocks, traceSum_blocks, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul, traceClass_apply]

/-! ### Supertraces -/

/-- **The supertrace of a word** `w = φ_(i 0) ⋯ φ_(i n)`, with derivatives of the letters. It is the sum over all types
`p` of the indices, with `r (p s) = src (i s)` and `r (p (s + 1)) = tgt (i s)`, of the words in the blocks
`φ_(i s)^(p s, p (s + 1))`, with the sign `(-1)^(ϖ (p 0) (|w| + 1))`. Here `s + 1` is the next letter, which is the
first one for the last letter. -/
def supertrace {n : ℕ} (j : Fin (n + 1) → Jet ι H) : Words o H :=
  ∑ p : {p : Fin (n + 1) → B // ∀ s, r (p s) = q.src (j s).1 ∧ r (p (finRotate _ s)) = q.tgt (j s).1},
    paritySign (parityBit (ϖ (p.1 0)) * (1 + ∑ s, parityBit (odd (j s).1))) •
      word (letterOdd o H) (List.ofFn fun s => (e.name ⟨((j s).1, p.1 s, p.1 (finRotate _ s)), p.2 s⟩, (j s).2))

/-- The product of the supertraces of the words of a list. An empty word does not occur. -/
def supertraces : List (List (Jet ι H)) → Words o H
  | [] => 1
  | [] :: _ => 0
  | (j :: w) :: L => supertrace e (fun s => (j :: w).get s) * supertraces L

/-- A closed word gives letters whose types fit together. -/
theorem closed_rotate {I : Type} {q : Types I A} {n : ℕ} (j : Fin (n + 1) → I) {a b : A}
    (h : q.IsPath a (List.ofFn j) b) :
    q.src (j 0) = a ∧ (∀ s : Fin n, q.tgt (j s.castSucc) = q.src (j s.succ)) ∧ q.tgt (j (Fin.last n)) = b := by
  induction n generalizing a with
  | zero =>
    simp only [List.ofFn_succ, List.ofFn_zero, Types.IsPath] at h
    exact ⟨h.1, fun s => s.elim0, h.2⟩
  | succ n ih =>
    rw [List.ofFn_succ] at h
    obtain ⟨h1, h2, h3⟩ := ih (fun s => j s.succ) h.2
    refine ⟨h.1, fun s => ?_, h3⟩
    refine Fin.cases ?_ (fun s => ?_) s
    · exact h1.symm
    · exact h2 s

/-- Products of closed words as letters with a permutation, such that the supertraces are products as well. -/
theorem exists_superTraces (L : List (List (Jet ι H))) (hL : ∀ w ∈ L, (letterTypes q H).IsClosed w) :
    ∃ (k : ℕ) (i : Fin k → ι) (π : Perm (Fin k)) (P : Jets (Fin k) H), q.Closed i π ∧ (L ≠ [] → 0 < k) ∧
      traces odd H i π P = wordProduct _ L ∧ superTraces e i π P = supertraces e L := by
  induction L with
  | nil =>
    refine ⟨0, Fin.elim0, 1, MvPolynomial.monomial 0 1, fun s => s.elim0, fun h => absurd rfl h, ?_, ?_⟩
    · rw [traces_monomial, one_smul, wordProduct_nil]
      rfl
    · rw [superTraces_apply, traceSum_blocks, Fintype.sum_eq_single ⟨Fin.elim0, fun s => s.elim0⟩ fun p hp =>
        absurd (Subtype.ext (funext fun s => s.elim0)) hp, traces_monomial, one_smul]
      change superSign _ _ _ • (1 : Words o H) = 1
      rw [superSign_zero, one_smul]
  | cons w L ih =>
    obtain ⟨k, i, π, P, h1, -, h2, h3⟩ := ih fun w hw => hL w (List.mem_cons_of_mem _ hw)
    obtain ⟨h4, a, h5⟩ := hL w List.mem_cons_self
    obtain ⟨j₀, w, rfl⟩ := List.exists_cons_of_ne_nil h4
    let j : Fin (w.length + 1) → Jet ι H := fun s => (j₀ :: w).get s
    have h6 : List.ofFn j = j₀ :: w := List.ofFn_get (j₀ :: w)
    rw [← h6] at h5
    obtain ⟨h7, h8, h9⟩ := closed_rotate j h5
    have hc : q.Closed (fun s => (j s).1) (finRotate (w.length + 1)) := fun s => by
      refine Fin.lastCases ?_ (fun s => ?_) s
      · rw [finRotate_last]
        exact h9.trans h7.symm
      · rw [finRotate_apply, Fin.coeSucc_eq_succ]
        exact h8 s
    let d : Fin (w.length + 1) × Fin H →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x => (j x.1).2 x.2
    have h10 (o : ι → Bool) : traces o H (fun s => (j s).1) (finRotate _) (MvPolynomial.monomial d 1) =
        word _ (j₀ :: w) := by
      rw [traces_monomial, one_smul, traceMonomial, ← h6]
      exact cycleProduct_rotate (letterOdd o H) j
    have h11 : superTraces e (fun s => (j s).1) (finRotate _) (MvPolynomial.monomial d 1) = supertrace e j := by
      rw [superTraces_apply, traceSum_blocks, supertrace]
      refine Finset.sum_congr rfl fun p _ => congrArg₂ (· • ·) (superSign_rotate _ _) ?_
      rw [traces_monomial, one_smul, traceMonomial]
      exact cycleProduct_rotate (letterOdd o H) fun s => (e.name (blockList _ _ p s), (j s).2)
    have h12 : Fin.append (fun s => (j s).1) i ∘ Fin.castAdd k = fun s => (j s).1 :=
      funext fun s => Fin.append_left _ _ s
    have h13 : Fin.append (fun s => (j s).1) i ∘ Fin.natAdd (w.length + 1) = i := funext fun s => Fin.append_right _ _ s
    refine ⟨w.length + 1 + k, Fin.append (fun s => (j s).1) i, sideBySide (finRotate _) π,
      MvPolynomial.rename (Prod.map (Fin.castAdd k) id) (MvPolynomial.monomial d 1) *
        MvPolynomial.rename (Prod.map (Fin.natAdd _) id) P, fun s => ?_, fun _ => by omega, ?_, ?_⟩
    · induction s using Fin.addCases with
      | left s => rw [sideBySide_left, Fin.append_left, Fin.append_left]; exact hc s
      | right s => rw [sideBySide_right, Fin.append_right, Fin.append_right]; exact h1 s
    · rw [traces_sideBySide, wordProduct_cons, ← h2, ← h10, h12, h13]
    · rw [superTraces_sideBySide, supertraces, ← h3, h12, h13]
      exact congrArg (· * _) h11

/-- **`S` maps a product of closed words to the product of the supertraces.** -/
theorem superClass_words (L : List (List (Jet ι H))) (h0 : L ≠ []) (hL : ∀ w ∈ L, (letterTypes q H).IsClosed w) :
    superClass H e (wordClass odd H (wordProduct _ L)) = wordClass o H (supertraces e L) := by
  obtain ⟨k, i, π, P, h1, h2, h3, h4⟩ := exists_superTraces e L hL
  rw [← h3, ← h4]
  exact superClass_traces e (h2 h0) h1 P

end Class

end HTProof.Uniform
end
