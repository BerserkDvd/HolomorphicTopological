module

public import HTProof.Fields.TensorMonomials
public import HTProof.Uniform.Values

/-!
# Uniform couplings

Layer F, for section 8 of `SPEC.md`. A uniform coupling of parity `d` is a finite sum of products of closed words, at
least one in each term, with coefficients in the polynomials in `ħ²` and the `ν_a`, modulo total derivatives. The
parities of a product of words and of its coefficient add up to `d`, and the coefficients are in the nilpotent ideal of
the parameters. On a defect the terms which contain only certain letters, those of the bulk fields, can have arbitrary
coefficients. These letters are given by a predicate `free` (`couplings`). For the bulk no letter is free.

* `mem_couplings_iff`: the uniform couplings are the sums of families of letters with a permutation which have these
  parities and coefficients (`TraceFamily.Good`).
* `TraceFamily.Good.expand`: the value for given indices has the same properties.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator TensorProduct
open Strings.Lines (Typed sizes)
open scoped Classical

variable {ι A I ν : Type} {R : Type} [Ring R] [Algebra ℂ R]

/-- The rows and the columns of `∂^n φ_i` have the types of those of `φ_i`. -/
def letterTypes (q : Types ι A) (H : ℕ) : Types (Jet ι H) A := ⟨fun j => q.src j.1, fun j => q.tgt j.1⟩

/-- **The uniform couplings** of parity `d`: the combinations of products of closed words `w ∈ L`, with `L ≠ []`, with
coefficients `c` such that the parities of the words and of `c` add up to `d`. The coefficient `c` is in the ideal of
the parameters, or all letters of the words are free. -/
def couplings (odd : ι → Bool) (q : Types ι A) (H : ℕ) (P : Parameters R) (free : ι → Prop) (d : ℕ) :
    Submodule ℂ (Classes odd H ⊗[ℂ] Coeff A R) :=
  Submodule.span ℂ {y | ∃ (L : List (List (Jet ι H))) (t : ℕ) (c : Coeff A R),
    L ≠ [] ∧ (∀ w ∈ L, (letterTypes q H).IsClosed w) ∧
    (c ∈ Coeff.ideal A P ∨ ∀ w ∈ L, ∀ j ∈ w, free j.1) ∧ Coeff.parity A P c = (-1 : ℂ) ^ t • c ∧
    (-1 : ℂ) ^ ((L.map (deg (letterOdd odd H))).sum + t) = (-1 : ℂ) ^ d ∧
    y = wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c}

variable {odd : ι → Bool} {q : Types ι A} {H : ℕ} {P : Parameters R} {free : ι → Prop} {d : ℕ}

namespace TraceFamily

variable (odd P free d) in
/-- The parities of every word and its coefficient add up to `d`, and the coefficient is in the ideal, or all letters
are free. -/
def Good (f : TraceFamily q H (Coeff A R)) : Prop :=
  ∀ i, (-1 : ℂ) ^ ((f.word i).degree odd + f.parity i) = (-1 : ℂ) ^ d ∧
    Coeff.parity A P (f.coeff i) = (-1 : ℂ) ^ f.parity i • f.coeff i ∧
      (f.coeff i ∈ Coeff.ideal A P ∨ ∀ s, free ((f.word i).label s))

/-- One product of words. -/
def single {S : Type} (X : TraceWord q H) (t : ℕ) (c : S) : TraceFamily q H S :=
  ⟨Unit, inferInstance, fun _ => X, fun _ => t, fun _ => c⟩

/-- Two families together. -/
def add {S : Type} (f g : TraceFamily q H S) : TraceFamily q H S where
  Index := f.Index ⊕ g.Index
  finite := inferInstance
  word := Sum.elim f.word g.word
  parity := Sum.elim f.parity g.parity
  coeff := Sum.elim f.coeff g.coeff

/-- The same words with the images of the coefficients under a map. -/
def map {S S' : Type} (f : TraceFamily q H S) (u : S → S') : TraceFamily q H S' :=
  ⟨f.Index, f.finite, f.word, f.parity, u ∘ f.coeff⟩

theorem sum_single {S : Type} [AddCommGroup S] [Module ℂ S] (X : TraceWord q H) (t : ℕ) (c : S) :
    (single X t c).sum odd = X.class' odd ⊗ₜ[ℂ] c := by
  change ∑ _i : Unit, X.class' odd ⊗ₜ[ℂ] c = _
  rw [Finset.univ_unique, Finset.sum_singleton]

theorem sum_add {S : Type} [AddCommGroup S] [Module ℂ S] (f g : TraceFamily q H S) :
    (f.add g).sum odd = f.sum odd + g.sum odd := Fintype.sum_sum_type _

theorem sum_map {S S' : Type} [AddCommGroup S] [Module ℂ S] [AddCommGroup S'] [Module ℂ S']
    (f : TraceFamily q H S) (u : S →ₗ[ℂ] S') : (f.map u).sum odd = u.lTensor _ (f.sum odd) := by
  simp only [sum, map_sum, LinearMap.lTensor_tmul]
  rfl

theorem Good.add {f g : TraceFamily q H (Coeff A R)} (hf : f.Good odd P free d) (hg : g.Good odd P free d) :
    (f.add g).Good odd P free d := Sum.forall.mpr ⟨hf, hg⟩

theorem Good.smul {f : TraceFamily q H (Coeff A R)} (hf : f.Good odd P free d) (z : ℂ) :
    (f.map (z • ·)).Good odd P free d := fun i => by
  obtain ⟨h1, h2, h3⟩ := hf i
  refine ⟨h1, ?_, h3.imp (fun h => Submodule.smul_mem _ z h) id⟩
  change Coeff.parity A P (z • f.coeff i) = (-1 : ℂ) ^ f.parity i • z • f.coeff i
  rw [map_smul, h2, smul_comm]

end TraceFamily

/-! ## Words and letters -/

theorem card_oddPlaces {k : ℕ} (i : Fin k → ι) : (oddPlaces odd i).card = ∑ s, (odd (i s)).toNat := by
  rw [oddPlaces, Finset.card_filter]
  exact Finset.sum_congr rfl fun s _ => by cases odd (i s) <;> rfl

/-- A product of closed words as letters with a permutation. If the words with a letter of a field in the set `S` have
only this letter, the letters of these fields are fixed by the permutation. -/
theorem exists_traceWord_alone (S : ι → Prop) (L : List (List (Jet ι H))) (h0 : L ≠ [])
    (hL : ∀ w ∈ L, (letterTypes q H).IsClosed w) (hS : ∀ w ∈ L, (∃ j ∈ w, S j.1) → w.length = 1) :
    ∃ (X : TraceWord q H) (n : ℕ), X.words = L.length ∧
      X.degree odd = (L.map (deg (letterOdd odd H))).sum ∧ (∀ s, ∃ w ∈ L, ∃ m, (X.label s, m) ∈ w) ∧
        wordClass odd H (wordProduct _ L) = (-1 : ℂ) ^ n • X.class' odd ∧ X.len = (L.map List.length).sum ∧
          ∀ s, S (X.label s) → X.next s = s := by
  obtain ⟨k, j, π, n, h1, h2, h3, h4, h5, h6, h7⟩ := exists_permutation_alone (letterOdd odd H) (letterTypes q H)
    (fun j => S j.1) L hL hS
  have hk : 0 < k := by
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil L h0
    have h7 := List.length_pos_iff.mpr (hL w hw).1
    have h8 := List.single_le_sum (l := L.map List.length) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hw)
    omega
  let p : Fin k × Fin H →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x => (j x.1).2 x.2
  refine ⟨⟨⟨k, hk, fun s => (j s).1, separate p⟩, π, h1⟩, n, h3, ?_, fun s => ?_, ?_, h2, h7⟩
  · rw [← h4]
    exact card_oddPlaces _
  · obtain ⟨w, hw, hs⟩ := h5 s
    exact ⟨w, hw, (j s).2, hs⟩
  · rw [h6, map_smul]
    refine congrArg (_ • ·) ?_
    change _ = traceClass odd H (fun s => (j s).1) π (jetClass k H (tensorJets (separate p)))
    rw [traceClass_apply, tensor_separate, traces_monomial, one_smul]
    rfl

/-- A product of closed words as letters with a permutation. -/
theorem exists_traceWord (L : List (List (Jet ι H))) (h0 : L ≠ []) (hL : ∀ w ∈ L, (letterTypes q H).IsClosed w) :
    ∃ (X : TraceWord q H) (n : ℕ), X.words = L.length ∧
      X.degree odd = (L.map (deg (letterOdd odd H))).sum ∧ (∀ s, ∃ w ∈ L, ∃ m, (X.label s, m) ∈ w) ∧
        wordClass odd H (wordProduct _ L) = (-1 : ℂ) ^ n • X.class' odd := by
  obtain ⟨X, n, h1, h2, h3, h4, -⟩ := exists_traceWord_alone (odd := odd) (fun _ => False) L h0 hL fun _ _ h =>
    (h.choose_spec.2).elim
  exact ⟨X, n, h1, h2, h3, h4⟩

/-- The words along a permutation are combinations of products of closed words. -/
theorem traces_mem {k : ℕ} (hk : 0 < k) {i : Fin k → ι} {π : Perm (Fin k)} (h : q.Closed i π) (Q : Jets (Fin k) H)
    {t : ℕ} {c : Coeff A R} (h1 : (-1 : ℂ) ^ ((oddPlaces odd i).card + t) = (-1 : ℂ) ^ d)
    (h2 : Coeff.parity A P c = (-1 : ℂ) ^ t • c) (h3 : c ∈ Coeff.ideal A P ∨ ∀ s, free (i s)) :
    traceClass odd H i π (jetClass k H Q) ⊗ₜ[ℂ] c ∈ couplings odd q H P free d := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' hQ hQ' => rw [map_add, map_add, add_tmul]; exact add_mem hQ hQ'
  | monomial p z =>
    rw [traceClass_apply, traces_monomial, map_smul, ← smul_tmul']
    refine Submodule.smul_mem _ z ?_
    let j (s : Fin k) : Jet ι H := (i s, fun a => p (s, a))
    obtain ⟨L, n, h4, h5, h6, h7, h8⟩ := closed_words (letterOdd odd H) (letterTypes q H) j π h
    rw [show traceMonomial i π p = cycleProduct (letterOdd odd H) π fun s => [j s] from rfl, h8, map_smul, ← smul_tmul']
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, t, c, ?_, h4, h3.imp id fun h9 w hw j' hj' => ?_, h2, ?_,
      rfl⟩)
    · rintro rfl
      -- a permutation of a set which is not empty has a cycle
      have h9 := cycleCount_card π
      rw [← h5, List.length_nil] at h9
      have h10 : Nonempty (Quot fun x y => y = π x) := ⟨Quot.mk _ ⟨0, hk⟩⟩
      exact absurd h9.symm Nat.card_pos.ne'
    · obtain ⟨s, rfl⟩ := h7 w hw j' hj'
      exact h9 s
    · rw [h6, ← h1, card_oddPlaces]

/-- **The uniform couplings are the sums of families of letters with a permutation**, with the parities and coefficients
of `TraceFamily.Good`. -/
theorem mem_couplings_iff {y : Classes odd H ⊗[ℂ] Coeff A R} :
    y ∈ couplings odd q H P free d ↔ ∃ f : TraceFamily q H (Coeff A R), f.Good odd P free d ∧ f.sum odd = y := by
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨L, t, c, h0, h1, h2, h3, h4, rfl⟩ := hy
      obtain ⟨X, n, -, h5, h6, h7⟩ := exists_traceWord (odd := odd) L h0 h1
      refine ⟨.single X t ((-1 : ℂ) ^ n • c), fun _ => ⟨?_, ?_, ?_⟩, ?_⟩
      · change (-1 : ℂ) ^ (X.degree odd + t) = _
        rw [h5, h4]
      · change Coeff.parity A P ((-1 : ℂ) ^ n • c) = (-1 : ℂ) ^ t • (-1 : ℂ) ^ n • c
        rw [map_smul, h3, smul_comm]
      · refine h2.imp (fun h => Submodule.smul_mem _ _ h) fun h s => ?_
        obtain ⟨w, hw, m, hm⟩ := h6 s
        exact h w hw _ hm
      · rw [TraceFamily.sum_single, h7, tmul_smul, smul_tmul']
    | zero => exact ⟨⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim⟩, fun i => i.elim, by
      simp [TraceFamily.sum]⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, rfl⟩ := hx
      obtain ⟨g, hg, rfl⟩ := hy
      exact ⟨f.add g, hf.add hg, TraceFamily.sum_add f g⟩
    | smul z x _ hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      refine ⟨f.map (z • ·), hf.smul z, ?_⟩
      rw [TraceFamily.sum, TraceFamily.sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => tmul_smul z _ _
  · rintro ⟨f, hf, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨h1, h2, h3⟩ := hf i
    exact traces_mem (f.word i).pos (f.word i).closed _ h1 h2 h3

/-! ## Values -/

section Values

variable {τ : I → A} {T : ℕ} (F : PairingData ν H T) (e : Names q τ odd F.odd) [Fintype I]

theorem hbar_power (P : Parameters R) (n : ℕ) (r : R) (t : ℕ) (hr : P.parity r = (-1 : ℂ) ^ t • r) :
    P.parity (P.hbar ^ n * r) = (-1 : ℂ) ^ t • (P.hbar ^ n * r) := by
  rw [map_mul, map_pow, P.even, hr, mul_smul_comm]

/-- **The parities and the coefficients of the value.** -/
theorem TraceFamily.Good.expand {f : TraceFamily q H (Coeff A R)} (hf : f.Good odd P free d) :
    (f.expand e P).Homogeneous F P d ∧ ∀ i, (f.expand e P).coeff i ∈ P.ideal ∨
      ∀ s, ∃ x : Entry q τ, free x.1.1 ∧ ((f.expand e P).word i).label s = e.name x := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun i => (hf i.1).2.2.imp (fun h => ?_) fun h s => ⟨_, h s, rfl⟩⟩
  · rw [← (hf i.1).1]
    exact congrArg (fun k => (-1 : ℂ) ^ (k + f.parity i.1)) ((f.word i.1).degree_entry e i.2)
  · refine hbar_power P _ _ _ ?_
    rw [Coeff.value_parity, (hf i.1).2.1, map_smul]
    rfl
  · exact P.ideal.mul_mem_left _ (Coeff.value_mem P _ h)

/-- The value of a uniform coupling without free letters is a coupling. -/
theorem value_mem {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : y ∈ couplings odd q H P (fun _ => False) d) :
    value F e P y ∈ Operator.couplings P.parity F.odd H P.ideal d := by
  obtain ⟨f, hf, rfl⟩ := mem_couplings_iff.mp hy
  obtain ⟨h1, h2⟩ := hf.expand F e
  rw [f.value_sum]
  refine Family.value_mem h1 fun i => (h2 i).resolve_right fun h => ?_
  obtain ⟨x, hx, -⟩ := h ⟨0, ((f.expand e P).word i).pos⟩
  exact hx

end Values

end HTProof.Uniform
end
