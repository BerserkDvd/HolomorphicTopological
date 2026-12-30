module

public import HTProof.Uniform.SuperExponents
public import HTProof.Uniform.Tuples
public import HTProof.Uniform.MatchingSum

/-!
# The signs of supertraces

Layer F, for statement M7 of `SPEC.md`, section 8. Let the rows and columns of the matrices have even and odd indices.
The product of the supertraces of some words is a sum of products of entries. If the letters and the entries are written
in the same order, the sign in front of a product of entries is `superSign y e π`. Here `y` are the parities of the
letters, `e` those of the indices of their rows, and `π` maps every letter to the next one of its word.

* `superSign_renumber`: letters in another order. `superSign_sideBySide` and `superSign_nextAll`: words one after the
  other. `superSign_rotate`: for one word the sign is `(-1)^(e₀ (|w| + 1))`, where `e₀` is the parity of the index of
  the first row and `|w|` that of the word. This is the sign in the definition of a supertrace.
* `superSign_matching`: the signs for a matching of the letters, if the parities of the indices are constant along the
  index lines. The sign of Koszul for the entries, the signs of the pairings of the entries and the signs of the
  supertraces of the words give the same signs for the letters and for the new words, and a factor `-1` for every closed
  index line with an odd index.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph
open Pairing.Operator.JetWord (owner place index)
open Strings.Lines (Typed sizes)
open scoped Classical

/-- **The sign of a supertrace**, for letters with the parities `y`, whose rows have indices with the parities `e`, and
for the permutation `π` which maps every letter to the next one of its word. -/
def superSign {k : ℕ} (y e : Fin k → ZMod 2) (π : Perm (Fin k)) : ℂ :=
  paritySign (superExponent (· < ·) y e (e ∘ π) π)

/-- The places of the odd letters. -/
def oddSet {k : ℕ} (a : Fin k → ZMod 2) : Finset (Fin k) := Finset.univ.filter fun s => a s = 1

theorem oddSet_bit {ι : Type} {k : ℕ} (odd : ι → Bool) (i : Fin k → ι) :
    oddSet (fun s => parityBit (odd (i s))) = oddPlaces odd i :=
  Finset.filter_congr fun _ _ => parityBit_eq_one

/-- The parities of the entries: that of the letter and those of the two indices. -/
def entryBits {k : ℕ} (y e : Fin k → ZMod 2) (π : Perm (Fin k)) : Fin k → ZMod 2 := y + (e + e ∘ π)

/-! ## The signs of Koszul -/

section Koszul

variable {k k' l : ℕ}

theorem paritySign_bit (P : Prop) (a b : ZMod 2) :
    (if P then (if a = 1 ∧ b = 1 then (-1 : ℂ) else 1) else 1) = paritySign ((if P then 1 else 0) * (a * b)) := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp [paritySign]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, paritySign_zero]

/-- The sign of Koszul for a new numbering of the letters. -/
theorem letterSign_bits (a : Fin k → ZMod 2) (ρ : Fin k ≃ Fin k') :
    letterSign (oddSet a) ρ = paritySign (inversions (· < ·) (fun u v => ρ u < ρ v) a) := by
  rw [letterSign, inversions, paritySign_sum]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [paritySign_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold before
  simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : u < v
  · rw [ite_eq_left h, ite_eq_left h, one_mul, ← paritySign_bit]
    by_cases h1 : ρ v < ρ u <;> simp [h1]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, zero_mul, paritySign_zero]

theorem isOrder_grouped {m : ℕ} (ρ : Fin l → Fin m) : IsOrder (grouped ρ) := by
  refine ⟨fun u h => h.elim (lt_irrefl _) fun h => lt_irrefl _ h.2, fun u v h => ?_⟩
  unfold grouped
  have := Fin.val_injective.ne h
  constructor
  · rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · exact h1.not_gt h3
    · exact h1.ne h3.symm
    · exact h3.ne h1.symm
    · exact h2.not_gt h4
  · intro h1
    push Not at h1
    rcases h1.1.lt_or_eq with h2 | h2
    · exact .inl h2
    · exact .inr ⟨h2, lt_of_le_of_ne (h1.2 h2.symm) h.symm⟩

/-- The sign of Koszul for the order of the letters which is given by a function `ρ`, if the letters are listed in the
order of their vertices. -/
theorem signs_bits {m n : ℕ} {w : Fin l → Fin n} (hw : Monotone w) (ρ : Fin l → Fin m) (a : Fin l → ZMod 2) :
    signs (oddSet a) (grouped w) (grouped ρ) = paritySign (inversions (· < ·) (grouped ρ) a) := by
  have h1 (u v : Fin l) : (if u < v then Koszul.flip (grouped w u v) (grouped ρ u v) else 1) =
      if before (· < ·) u v * before (grouped ρ) v u = 1 then -1 else 1 := by
    by_cases h : u < v
    · have h2 : grouped w u v := (hw h.le).lt_or_eq.imp_right fun h3 => ⟨h3, h⟩
      rw [ite_eq_left h, show before (· < ·) u v = 1 from ite_eq_left h, one_mul]
      unfold Koszul.flip before
      by_cases h3 : grouped ρ v u
      · have h4 := ((isOrder_grouped ρ).2 u v h.ne).mp h3
        rw [ite_eq_right fun h5 => h4 (h5.mp h2), ite_eq_left h3, ite_eq_left rfl]
      · have h4 := not_not.mp (((isOrder_grouped ρ).2 u v h.ne).not.mp h3)
        rw [ite_eq_left ⟨fun _ => h4, fun _ => h2⟩, ite_eq_right h3, ite_eq_right (by decide)]
    · rw [ite_eq_right h, show before (· < ·) u v = 0 from ite_eq_right h, zero_mul, ite_eq_right (by decide)]
  rw [signs, inversions, paritySign_sum, oddSet, Finset.prod_filter]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [paritySign_sum, Finset.prod_filter]
  rcases bit_cases (a u) with h | h
  · rw [ite_eq_right (by rw [h]; decide)]
    exact (Finset.prod_eq_one fun v _ => by rw [h, zero_mul, mul_zero, paritySign_zero]).symm
  · rw [ite_eq_left h]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [h1, h, one_mul]
    generalize before (· < ·) u v * before (grouped ρ) v u = p, a v = b
    rcases bit_cases p with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp [paritySign]

/-- **The letters in another order.** The sign changes by the signs of Koszul for the letters and for the entries. -/
theorem superSign_renumber (y e : Fin k → ZMod 2) (π : Perm (Fin k)) (ρ : Fin k ≃ Fin k') :
    superSign (y ∘ ρ.symm) (e ∘ ρ.symm) (ρ.permCongr π) =
      letterSign (oddSet y) ρ * letterSign (oddSet (entryBits y e π)) ρ * superSign y e π := by
  have h1 := superExponent_equiv (r := (· < ·)) (y := y ∘ ρ.symm) (e := e ∘ ρ.symm)
    (f := (e ∘ ρ.symm) ∘ ρ.permCongr π) ρ (π := ρ.permCongr π) (π' := π) fun u => by
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have h2 (a : Fin k → ZMod 2) : (a ∘ ρ.symm) ∘ ρ = a := funext fun u => congrArg a (ρ.symm_apply_apply u)
  have h3 : ((e ∘ ρ.symm) ∘ ρ.permCongr π) ∘ ρ = e ∘ π := funext fun u => by
    simp [Equiv.permCongr_apply]
  rw [h2, h2, h3] at h1
  have h4 := superExponent_order (y := y) (e := e) (isOrder_lt (X := Fin k)) (isOrder_lt.comap ρ.injective) π
    (f := e ∘ π) fun _ => rfl
  rw [superSign, superSign, ← h1, letterSign_bits, letterSign_bits, ← paritySign_add, ← paritySign_add]
  refine congrArg paritySign ?_
  unfold entryBits
  rw [← h4]
  linear_combination -superExponent (· < ·) y e (e ∘ π) π * CharTwo.two_eq_zero (R := ZMod 2)

end Koszul

/-! ## Words one after the other -/

section Words

variable {m k n : ℕ}

theorem sum_next {X : Type} [Fintype X] (e : X → ZMod 2) (π : Perm X) : ∑ u, e (π u) = ∑ u, e u :=
  Equiv.sum_comp π e

/-- **Two groups of words one after the other.** -/
theorem superSign_sideBySide (y e : Fin (m + k) → ZMod 2) (σ : Perm (Fin m)) (π : Perm (Fin k)) :
    superSign y e (sideBySide σ π) = superSign (y ∘ Fin.castAdd k) (e ∘ Fin.castAdd k) σ *
      superSign (y ∘ Fin.natAdd m) (e ∘ Fin.natAdd m) π := by
  have h1 := superExponent_equiv (r := (· < ·)) (y := y) (e := e) (f := e ∘ sideBySide σ π) (finSumFinEquiv (m := m)
    (n := k)) (π := sideBySide σ π) (π' := Sum.map σ π) fun u => by
      rcases u with u | u <;> simp
  rw [superExponent_sum (r := (· < ·)) (s := (· < ·)) (fun u v => by simpa using castAdd_lt_castAdd)
    (fun u v => by simp)
    (fun u v => by simpa using ⟨castAdd_lt_natAdd u v, (castAdd_lt_natAdd u v).le⟩)] at h1
  · rw [superSign, superSign, superSign, ← h1, paritySign_add]
    congr 3 <;> funext u <;> simp
  · simpa using sum_next (e ∘ Fin.castAdd k) σ

/-- **One word.** -/
theorem superSign_rotate (y e : Fin (k + 1) → ZMod 2) :
    superSign y e (finRotate (k + 1)) = paritySign (e 0 * (1 + ∑ t, y t)) :=
  congrArg paritySign (superExponent_rotate y e _ fun _ => rfl)

theorem superSign_zero (y e : Fin 0 → ZMod 2) (π : Perm (Fin 0)) : superSign y e π = 1 := by
  rw [superSign, superExponent, keptPairs]
  simp [paritySign_zero]

variable {ι A : Type} {q : Types ι A} {H : ℕ} (x : Fin n → TraceWord q H)

/-- **The words at several vertices.** The letters are listed in the order of the vertices. -/
theorem superSign_nextAll (y e : Fin (JetWord.size (lists x)) → ZMod 2) :
    superSign y e (nextAll x) = ∏ v, superSign (y ∘ place (lists x) v) (e ∘ place (lists x) v) (x v).next := by
  let g : (Σ v, Fin (x v).len) ≃ Fin (JetWord.size (lists x)) := ((index (lists x)).toEquiv.trans ofLex).symm
  have hg (v : Fin n) (j : Fin (x v).len) : g ⟨v, j⟩ = place (lists x) v j := rfl
  have h0 (a b : Σ v, Fin (x v).len) : g a < g b ↔ toLex a < toLex b := (index (lists x)).symm.lt_iff_lt
  have h1 := superExponent_equiv (r := (· < ·)) (y := y) (e := e) (f := e ∘ nextAll x) g (π := nextAll x)
    (π' := fun a => ⟨a.1, (x a.1).next a.2⟩) fun a => (nextAll_place x a.1 a.2).symm
  rw [superExponent_sigma (s := fun v => (· < ·)) (π := fun v => (x v).next)] at h1
  · rw [superSign, ← h1, paritySign_sum]
    refine Finset.prod_congr rfl fun v _ => congrArg paritySign ?_
    congr 1
    funext j
    exact congrArg e (nextAll_place x v j)
  · intro v j j'
    exact (JetWord.place_strict (lists x) v).lt_iff_lt
  · intro v v' j j' h
    have h2 : g ⟨v, j⟩ < g ⟨v', j'⟩ := (h0 _ _).mpr (Sigma.Lex.lt_def.mpr (.inl h))
    exact ⟨h2, h2.not_gt⟩
  · intro v
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (sum_next (e ∘ place (lists x) v) (x v).next)
    exact congrArg e (nextAll_place x v j)

end Words

/-! ## The cycles along the index lines -/

section Lines

variable {l k : ℕ}

/-- The sign of a permutation as a number of inversions. -/
theorem inversions_sign (π : Perm (Fin k)) :
    inversions (· < ·) (fun u v => π u < π v) (fun _ => 1) = ((k + cycleCount π : ℕ) : ZMod 2) := by
  refine paritySign_injective ?_
  have h1 : paritySign (inversions (· < ·) (fun u v => π u < π v) fun _ => 1) = ((Perm.sign π : ℤ) : ℂ) := by
    rw [inversions, paritySign_sum, Perm.sign_eq_prod_prod_Ioi, Units.coe_prod, Int.cast_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [paritySign_sum, Units.coe_prod, Int.cast_prod, ← Finset.prod_subset (Finset.subset_univ (Finset.Ioi u))]
    · refine Finset.prod_congr rfl fun v hv => ?_
      have h2 := Finset.mem_Ioi.mp hv
      rw [show before (· < ·) u v = 1 from ite_eq_left h2, one_mul, mul_one, mul_one]
      by_cases h3 : π u < π v
      · rw [show before (fun u v => π u < π v) v u = 0 from ite_eq_right h3.not_gt, ite_eq_left h3, paritySign_zero]
        simp
      · have h4 := (lt_or_gt_of_ne (π.injective.ne h2.ne)).resolve_left h3
        rw [show before (fun u v => π u < π v) v u = 1 from ite_eq_left h4, ite_eq_right h3, paritySign_one]
        simp
    · intro v _ hv
      rw [show before (· < ·) u v = 0 from ite_eq_right fun h => hv (Finset.mem_Ioi.mpr h), zero_mul, zero_mul,
        paritySign_zero]
  rw [h1, paritySign_cast, sign_cycleCount]
  push_cast
  rfl

/-- **The inversions of a permutation along the index lines.** Let `φ` and the remaining letters `f k` define index
lines, and let `ψ` be a permutation such that a function is invariant under `ψ` if and only if it is constant along the
lines: every line is closed up to a cycle. Let the parity `e` be constant along the lines. The number of the inversions
of `ψ` between odd letters is, modulo two, the number of the odd letters, plus the number of the odd closed lines, plus
the number of the odd remaining letters. -/
theorem inversions_lines (φ : Perm (Fin l)) {f : Fin k → Fin l} (hf : Function.Injective f) (ψ : Perm (Fin l))
    (h : ∀ {Y : Type} (b : Fin l → Y), Lines.Constant φ f b ↔ ∀ x, b (ψ x) = b x) {e : Fin l → ZMod 2}
    (he : Lines.Constant φ f e) : inversions (· < ·) (fun u v => ψ u < ψ v) e =
      ∑ x, e x + (∑ c : Lines.Closed φ hf, e c.1.out + ∑ j, e (f j)) := by
  have he' := (h e).mp he
  let S := Finset.univ.filter fun x => e x = 1
  have hS (x) : x ∈ S ↔ e x = 1 := by simp [S]
  let g : Fin S.card ≃o S := S.orderIsoOfFin rfl
  -- the permutation of the odd letters
  let ψ' : Perm (Fin S.card) := g.toEquiv.symm.permCongr (ψ.subtypePerm fun x => by rw [hS, hS, he'])
  have h1 (i) : (g (ψ' i)).1 = ψ (g i).1 := by
    have h2 : g (ψ' i) = (ψ.subtypePerm fun x => by rw [hS, hS, he']) (g i) := by
      simp [ψ', Equiv.permCongr_apply]
    rw [h2]
    rfl
  have h3 : inversions (· < ·) (fun u v => ψ u < ψ v) e =
      inversions (· < ·) (fun i j => ψ' i < ψ' j) fun _ => 1 := by
    have h4 (F : Fin l → ZMod 2) (hF : ∀ x, e x = 0 → F x = 0) : ∑ x, F x = ∑ i, F (g i).1 := by
      refine Eq.trans ?_ (g.toEquiv.sum_comp fun x : S => F x.1).symm
      rw [Finset.sum_coe_sort S F]
      refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hF x ?_).symm
      exact (bit_cases (e x)).resolve_right fun h => hx ((hS x).mpr h)
    have h5 (i) : e (g i).1 = 1 := (hS _).mp (g i).2
    rw [inversions, h4 _ fun x hx => Finset.sum_eq_zero fun v _ => by rw [hx, zero_mul, mul_zero]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h4 _ fun x hx => by rw [hx, mul_zero, mul_zero]]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h5, h5, show before (· < ·) (g i).1 (g j).1 = before (· < ·) i j from before_congr g.lt_iff_lt,
      show before (fun u v => ψ u < ψ v) (g j).1 (g i).1 = before (fun i j => ψ' i < ψ' j) j i from
        before_congr (by rw [← h1, ← h1]; exact g.lt_iff_lt)]
  -- the colourings with two colours of the odd letters
  let τ : Option (Fin 2) → ZMod 2 := fun i => if i = none then 0 else 1
  have h4 : sizes τ 0 = 1 ∧ sizes τ 1 = 2 := by
    constructor <;> rw [sizes, Nat.card_eq_fintype_card, Fintype.card_subtype] <;> decide
  have h5 (t : ZMod 2) : sizes τ t = 2 ^ t.val := by
    rcases bit_cases t with rfl | rfl
    · rw [h4.1]; rfl
    · rw [h4.2]; rfl
  have h6 : (2 : ℕ) ^ cycleCount ψ' = 2 ^ (∑ c : Lines.Closed φ hf, (e c.1.out).val + ∑ j, (e (f j)).val) := by
    have h7 := Lines.sum_lines φ hf τ e he (fun _ => (1 : ℕ))
    have h8 : Fintype.card (Typed τ (e ∘ f)) = 2 ^ ∑ j, (e (f j)).val := by
      have h9 : Typed τ (e ∘ f) ≃ ∀ j, {i // τ i = e (f j)} :=
        Equiv.subtypePiEquivPi (p := fun {j} i => τ i = e (f j))
      rw [Fintype.card_congr h9, Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← h5, sizes, Nat.card_eq_fintype_card]
    rw [pow_add, ← Finset.prod_pow_eq_pow_sum, ← h8, Finset.prod_congr rfl fun c _ => (h5 _).symm,
      ← Lines.card_fixed 2 ψ']
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul, mul_one] at h7
    have h9 : ∑ a : Typed τ e, (if Lines.Constant φ f a.1 then 1 else 0) =
        Fintype.card {a : Typed τ e // Lines.Constant φ f a.1} := by
      rw [Fintype.card_subtype, Finset.card_filter]
    rw [← h7, h9]
    refine Fintype.card_congr ?_
    -- a colouring of the odd letters is a typed colouring of all letters
    refine ⟨fun a => ⟨⟨fun x => if hx : x ∈ S then some (a.1 (g.symm ⟨x, hx⟩)) else none, fun x => ?_⟩, ?_⟩,
      fun b => ⟨fun i => (b.1.1 (g i).1).getD 0, fun i => ?_⟩, fun a => ?_, fun b => ?_⟩
    · dsimp only
      by_cases hx : x ∈ S
      · rw [dite_eq_left hx, (hS x).mp hx]
        rfl
      · rw [dite_eq_right hx, (bit_cases (e x)).resolve_right fun h => hx ((hS x).mpr h)]
        rfl
    · refine (h _).mpr fun x => ?_
      by_cases hx : x ∈ S
      · have hx' : ψ x ∈ S := (hS _).mpr ((he' x).trans ((hS x).mp hx))
        refine (dite_eq_left hx').trans (Eq.trans ?_ (dite_eq_left hx).symm)
        refine congrArg some (Eq.trans (congrArg a.1 (g.injective (Subtype.ext ?_))) (a.2 (g.symm ⟨x, hx⟩)))
        rw [h1, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
      · have hx' : ψ x ∉ S := fun h => hx ((hS _).mpr ((he' x).symm.trans ((hS _).mp h)))
        have h10 : (if hx : x ∈ S then some (a.1 (g.symm ⟨x, hx⟩)) else none) = none := dite_eq_right hx
        exact (dite_eq_right hx').trans h10.symm
    · dsimp only
      rw [h1, (h _).mp b.2]
    · refine Subtype.ext (funext fun i => ?_)
      change (if hx : (g i).1 ∈ S then some (a.1 (g.symm ⟨(g i).1, hx⟩)) else none).getD 0 = _
      rw [dite_eq_left (g i).2, Option.getD_some]
      exact congrArg a.1 (g.symm_apply_apply i)
    · refine Subtype.ext (Subtype.ext (funext fun x => ?_))
      change (if hx : x ∈ S then some ((b.1.1 (g (g.symm ⟨x, hx⟩)).1).getD 0) else none) = _
      have hb := b.1.2 x
      by_cases hx : x ∈ S
      · rw [dite_eq_left hx, OrderIso.apply_symm_apply]
        rw [(hS x).mp hx] at hb
        cases h9 : b.1.1 x with
        | none =>
          rw [h9] at hb
          exact absurd hb (by decide)
        | some i => rfl
      · rw [dite_eq_right hx]
        rw [(bit_cases (e x)).resolve_right fun h => hx ((hS x).mpr h)] at hb
        cases h9 : b.1.1 x with
        | none => rfl
        | some i =>
          rw [h9] at hb
          exact absurd hb (by change (1 : ZMod 2) ≠ 0; decide)
  have h7 (t : ZMod 2) : ((t.val : ℕ) : ZMod 2) = t := ZMod.natCast_zmod_val t
  have h8 : ((S.card : ℕ) : ZMod 2) = ∑ x, e x := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases bit_cases (e x) with hx | hx <;> simp [hx]
  rw [h3, inversions_sign, Nat.cast_add, h8, Nat.pow_right_injective le_rfl h6, Nat.cast_add, Nat.cast_sum,
    Nat.cast_sum]
  simp only [h7]

end Lines

/-! ## One matching -/

section Matching

variable {n l : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w) (σ : Perm (Fin l))

/-- The letters as the first and second letters of the pairs and the remaining letters. -/
def pairLetters : (Σ _ : Fin p.val.card, Bool) ⊕ Fin (unused p).card ≃ Fin l :=
  ((Equiv.sumCongr ((Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)))
    (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)).trans (places p).symm

theorem pairLetters_false (j : Fin p.val.card) :
    pairLetters p (.inl ⟨j, false⟩) = Surface.start (places p) j := rfl

theorem pairLetters_true (j : Fin p.val.card) :
    pairLetters p (.inl ⟨j, true⟩) = Surface.finish (places p) j := rfl

theorem pairLetters_rest (k : Fin (unused p).card) :
    pairLetters p (.inr k) = Surface.rest (places p) k := rfl

/-- The permutation which exchanges the two letters of every pair, and which maps a remaining letter to the next one of
its new word. -/
def closedUp : Perm (Fin l) := (pairLetters p).permCongr
  (Equiv.sumCongr (Equiv.sigmaCongrRight fun _ => Bool.involutive_not.toPerm not) (newWords p σ))

theorem closedUp_pairLetters (x : (Σ _ : Fin p.val.card, Bool) ⊕ Fin (unused p).card) :
    closedUp p σ (pairLetters p x) = pairLetters p (Sum.map (fun x => ⟨x.1, !x.2⟩) (newWords p σ) x) := by
  rw [closedUp, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases x with x | x <;> rfl

theorem closedUp_start (j : Fin p.val.card) :
    closedUp p σ (Surface.start (places p) j) = Surface.finish (places p) j :=
  closedUp_pairLetters p σ (.inl ⟨j, false⟩)

theorem closedUp_finish (j : Fin p.val.card) :
    closedUp p σ (Surface.finish (places p) j) = Surface.start (places p) j :=
  closedUp_pairLetters p σ (.inl ⟨j, true⟩)

theorem closedUp_rest (k : Fin (unused p).card) :
    closedUp p σ (Surface.rest (places p) k) = Surface.rest (places p) (newWords p σ k) :=
  closedUp_pairLetters p σ (.inr k)

/-- A function is constant along the index lines if and only if it does not see the difference between the next letter
for `σ` and for `closedUp p σ`. -/
theorem constant_closedUp {Y : Type} (b : Fin l → Y) :
    Lines.Constant (Surface.boundary (places p) σ) (Surface.rest (places p)) b ↔
      ∀ x, b (((closedUp p σ).symm.trans σ) x) = b x := by
  have h1 : (∀ x, b (((closedUp p σ).symm.trans σ) x) = b x) ↔ ∀ u, b (σ u) = b (closedUp p σ u) := by
    constructor
    · intro h u
      have h2 := h (closedUp p σ u)
      rwa [Equiv.trans_apply, Equiv.symm_apply_apply] at h2
    · intro h x
      have h2 := h ((closedUp p σ).symm x)
      rwa [Equiv.apply_symm_apply] at h2
  rw [h1]
  constructor
  · intro h
    have h2 := (Surface.constant_boundary (places p) σ b).mp h
    refine Surface.letter_cases (places p) (P := fun u => b (σ u) = b (closedUp p σ u)) (fun j => ?_) (fun j => ?_)
      fun k => ?_
    · rw [closedUp_start, (h2 j).2]
    · rw [closedUp_finish, (h2 j).1]
    · rw [closedUp_rest, ← Surface.boundary_rest]
      exact Lines.apply_next _ (Surface.rest_injective (places p)) h k
  · intro h
    refine (Surface.constant_boundary (places p) σ b).mpr fun j => ⟨?_, ?_⟩
    · rw [h, closedUp_finish]
    · rw [h, closedUp_start]

variable {p σ} (hw : Monotone w) (y : Fin l → ZMod 2) {e : Fin l → ZMod 2}
  (he : ∀ d ∈ p.val, e (ofLex d).1 = e (σ (ofLex d).2) ∧ e (σ (ofLex d).1) = e (ofLex d).2)

/-- The order of the letters for a matching: the pairs one after the other, and then the remaining letters. -/
theorem rankOf_order (p : Matching w) :
    (∀ (j : Fin p.val.card) (a b : Bool), grouped (rankOf p) (pairLetters p (.inl ⟨j, a⟩))
      (pairLetters p (.inl ⟨j, b⟩)) ↔ a = false ∧ b = true) ∧
    (∀ (i j : Fin p.val.card) (a b : Bool), i < j → grouped (rankOf p) (pairLetters p (.inl ⟨i, a⟩))
      (pairLetters p (.inl ⟨j, b⟩)) ∧ ¬grouped (rankOf p) (pairLetters p (.inl ⟨j, b⟩)) (pairLetters p (.inl ⟨i, a⟩))) ∧
    (∀ x k, grouped (rankOf p) (pairLetters p (.inl x)) (pairLetters p (.inr k)) ∧
      ¬grouped (rankOf p) (pairLetters p (.inr k)) (pairLetters p (.inl x))) ∧
    ∀ i j, grouped (rankOf p) (pairLetters p (.inr i)) (pairLetters p (.inr j)) ↔ i < j := by
  have h1 (j) (a) : rankOf p (pairLetters p (.inl ⟨j, a⟩)) = j.castSucc := by
    unfold rankOf
    cases a
    · rw [pairLetters_false, Surface.start, Equiv.apply_symm_apply]; rfl
    · rw [pairLetters_true, Surface.finish, Equiv.apply_symm_apply]; rfl
  have h2 (k) : rankOf p (pairLetters p (.inr k)) = Fin.last _ := by
    unfold rankOf
    rw [pairLetters_rest, Surface.rest, Equiv.apply_symm_apply]; rfl
  have h3 (j) : pairLetters p (.inl ⟨j, false⟩) < pairLetters p (.inl ⟨j, true⟩) := p.prop.ordered _ (label_mem p j)
  have h4 {x y} (h : rankOf p x < rankOf p y) : grouped (rankOf p) x y ∧ ¬grouped (rankOf p) y x :=
    ⟨.inl h, fun h5 => h5.elim h.not_gt fun h5 => h.ne h5.1.symm⟩
  refine ⟨fun j a b => ?_, fun i j a b hij => h4 (by rw [h1, h1]; exact hij), fun x k => h4 ?_, fun i j => ?_⟩
  · unfold grouped
    rw [h1, h1]
    simp only [lt_irrefl, true_and, false_or]
    cases a <;> cases b
    · simp
    · simpa using h3 j
    · simpa using (h3 j).le
    · simp
  · rw [h1 x.1 x.2, h2]
    exact Fin.castSucc_lt_last _
  · unfold grouped
    rw [h2, h2]
    simp only [lt_irrefl, true_and, false_or]
    exact (freeLabel p).lt_iff_lt

include he in
/-- The exponent for the letters in the order of the matching, if every pair is a word of two letters. -/
theorem superExponent_matching : superExponent (grouped (rankOf p)) y e (e ∘ σ) (closedUp p σ) =
    ∑ j, e (Surface.start (places p) j) * (1 + (y (Surface.start (places p) j) + y (Surface.finish (places p) j))) +
      superExponent (· < ·) (y ∘ freeLabel p) (e ∘ freeLabel p) ((e ∘ freeLabel p) ∘ newWords p σ) (newWords p σ) := by
  obtain ⟨o1, o2, o3, o4⟩ := rankOf_order p
  have hc := (constant_iff (p := p) (σ := σ) e).mpr he
  have hf (u) : e (σ u) = e (closedUp p σ u) := by
    have h := (constant_closedUp p σ e).mp hc (closedUp p σ u)
    rwa [Equiv.trans_apply, Equiv.symm_apply_apply] at h
  have h1 := superExponent_equiv (r := grouped (rankOf p)) (y := y) (e := e) (f := e ∘ σ) (pairLetters p)
    (π := closedUp p σ) (π' := Sum.map (fun x => ⟨x.1, !x.2⟩) (newWords p σ)) fun u => (closedUp_pairLetters p σ u).symm
  have h2 (j a) : e (σ (pairLetters p (.inl ⟨j, a⟩))) = e (pairLetters p (.inl ⟨j, !a⟩)) := by
    rw [hf, closedUp_pairLetters]
    rfl
  have h3 (j) : ∑ a, e (σ (pairLetters p (.inl ⟨j, a⟩))) = ∑ a, e (pairLetters p (.inl ⟨j, a⟩)) := by
    simp only [h2, Fintype.sum_bool, Bool.not_true, Bool.not_false]
    exact add_comm _ _
  rw [← h1, superExponent_sum (r := fun x x' => grouped (rankOf p) (pairLetters p (.inl x)) (pairLetters p (.inl x')))
    (s := (· < ·)) (fun _ _ => Iff.rfl) o4 o3]
  · rw [superExponent_sigma (s := fun j a b => a = false ∧ b = true) (fun j a b => o1 j a b) o2 (π := fun _ => not)]
    · congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        exact superExponent_pair (fun _ _ => Iff.rfl) _ _ _ fun a => h2 j a
      · congr 1
        funext k
        exact (hf _).trans (congrArg e (closedUp_rest p σ k))
    · exact h3
  · rw [Fintype.sum_sigma, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => h3 j

include hw he in
/-- **The signs for a matching.** Let the parities `e` of the indices be constant along the index lines, as in the
pairings of the matrix entries. In the theory of the entries the sign of Koszul is that for the parities of the entries,
and the pairing of the entries of a pair of letters `a`, `b` in this order has the sign
`(-1)^((y a + y b) e a + e b)`. Together with the sign of the supertraces of the words this is the sign of Koszul for
the letters, times the sign of the supertraces of the new words, and a factor `-1` for every odd closed index line. -/
theorem superSign_matching : superSign y e σ *
    signs (oddSet (entryBits y e σ)) (grouped w) (grouped (rankOf p)) *
      ∏ d ∈ p.val, paritySign ((y (ofLex d).1 + y (ofLex d).2) * e (ofLex d).1 + e (ofLex d).2) =
    signs (oddSet y) (grouped w) (grouped (rankOf p)) *
      superSign (y ∘ freeLabel p) (e ∘ freeLabel p) (newWords p σ) *
        ∏ c : ClosedLine p σ, paritySign (e c.1.out) := by
  have hc := (constant_iff (p := p) (σ := σ) e).mpr he
  have hf (u) : (e ∘ σ) u = e (closedUp p σ u) := by
    have h := (constant_closedUp p σ e).mp hc (closedUp p σ u)
    rwa [Equiv.trans_apply, Equiv.symm_apply_apply] at h
  have h1 := superExponent_kept (r := (· < ·)) (y := y) (e := e) (f := e ∘ σ) σ (closedUp p σ)
  rw [keptPairs_inversions (e := e) isOrder_lt σ (closedUp p σ) hf] at h1
  have h2 : inversions (· < ·) (fun u v => σ ((closedUp p σ).symm u) < σ ((closedUp p σ).symm v)) e = _ :=
    inversions_lines (Surface.boundary (places p) σ) (Surface.rest_injective (places p))
      ((closedUp p σ).symm.trans σ) (fun b => constant_closedUp p σ b) hc
  have h3 := superExponent_order (y := y) (e := e) (f := e ∘ σ) isOrder_lt (isOrder_grouped (rankOf p))
    (closedUp p σ) hf
  rw [superExponent_matching y he] at h3
  have h4 : ∑ x, e x = ∑ j, (e (Surface.start (places p) j) + e (Surface.finish (places p) j)) +
      ∑ k, e (Surface.rest (places p) k) := by
    rw [← (pairLetters p).sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) rfl
    rw [Fintype.sum_bool]
    exact add_comm _ _
  have h5 : ∏ d ∈ p.val, paritySign ((y (ofLex d).1 + y (ofLex d).2) * e (ofLex d).1 + e (ofLex d).2) =
      paritySign (∑ j, ((y (Surface.start (places p) j) + y (Surface.finish (places p) j)) *
        e (Surface.start (places p) j) + e (Surface.finish (places p) j))) := by
    rw [paritySign_sum, ← prod_labels p]
    rfl
  rw [signs_bits hw, signs_bits hw, h5, superSign, superSign, ← paritySign_sum, ← paritySign_add, ← paritySign_add,
    ← paritySign_add, ← paritySign_add]
  refine congrArg paritySign ?_
  unfold entryBits
  rw [h2, h4] at h1
  let S := Surface.start (places p)
  let F := Surface.finish (places p)
  have h6 : ∑ j, e (S j) * (1 + (y (S j) + y (F j))) = ∑ j, e (S j) + ∑ j, (y (S j) + y (F j)) * e (S j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h7 : ∑ j, ((y (S j) + y (F j)) * e (S j) + e (F j)) =
      ∑ j, (y (S j) + y (F j)) * e (S j) + ∑ j, e (F j) := Finset.sum_add_distrib
  rw [h6] at h3
  rw [h7]
  rw [Finset.sum_add_distrib] at h1
  linear_combination h1 - h3 + (∑ j, (y (S j) + y (F j)) * e (S j) + ∑ j, e (F j) -
    inversions (· < ·) (grouped (rankOf p)) y + ∑ j, e (S j) + ∑ k, e (Surface.rest (places p) k)) *
      CharTwo.two_eq_zero (R := ZMod 2)

end Matching

end HTProof.Uniform
end
