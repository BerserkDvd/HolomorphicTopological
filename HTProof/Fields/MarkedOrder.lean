module

public import HTProof.Fields.OddParameters
public import HTProof.Fields.OddShift

/-!
# The order of a product with a marked factor

Layer F, for statement D12 of `SPEC.md`. Let `I` be the ideal of the parameters, and add an odd
parameter `θ`. Consider a product in which the coefficients of `θ` of all factors are in `I^m`. Its
coefficient of `θ` is in `I^(m+1)` if one factor has the constant part in `I` and the coefficient of
`θ` in `I^(m+1)`, or if the constant parts of two factors are in `I` (`prod_deep`).

So let `θ z` be a direction with coefficients in `I^m`. Modulo `I^(m+1)` a graph contributes to the
variation along `θ z` only if it has one vertex `z`, and no other vertex with a coefficient in `I`
(`leading_weight`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul OddExtension Operator
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {m : ℕ}

namespace OddExtension

/-- The constant part is in the ideal, and the coefficient of `θ` is in its power `m+1`. -/
def Deep (m : ℕ) (y : Ext P.parity) : Prop :=
  body P.parity y ∈ P.ideal ∧ coeff P.parity y ∈ P.ideal^(m+1)

/-- **The order of a product.** Let the coefficients of `θ` of all factors be in `I^m`. Then the
coefficient of `θ` of the product is in `I^m`. If the constant part of one factor is in `I`, so is
that of the product. If one factor is `Deep`, or if the constant parts of two factors are in `I`,
the product is `Deep`. -/
theorem prod_deep {β : Type} (x : β → Ext P.parity) (hm : 0 < m)
    (hx : ∀ i, coeff P.parity (x i) ∈ P.ideal^m) (l : List β) :
    coeff P.parity (l.map x).prod ∈ P.ideal^m ∧
      ((∃ i ∈ l, body P.parity (x i) ∈ P.ideal) → body P.parity (l.map x).prod ∈ P.ideal) ∧
      (((∃ i ∈ l, Deep P m (x i)) ∨ ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ body P.parity (x i) ∈ P.ideal ∧
        body P.parity (x j) ∈ P.ideal) → Deep P m (l.map x).prod) := by
  have hr (k : ℕ) {a : R} (b : R) (ha : a ∈ P.ideal^k) : a * b ∈ P.ideal^k :=
    right_mem _ _ P.invol P.graded (map_ideal_power _ P.stable k) a b ha
  have h1 := (Submodule.pow_succ' P.ideal hm.ne').symm
  induction l with
  | nil => simp [coeff_one]
  | cons a l ih =>
    obtain ⟨h2, h3, h4⟩ := ih
    have h5 {y : R} (h : body P.parity (x a) ∈ P.ideal) : body P.parity (x a) * y ∈ P.ideal :=
      right_mem _ _ P.invol P.graded P.stable _ _ h
    have h6 {y : R} (h : y ∈ P.ideal) :
        coeff P.parity (x a) * P.parity y ∈ P.ideal^(m+1) := by
      rw [Submodule.pow_succ]
      exact Ideal.mul_mem_mul (hx a) (P.stable _ h)
    have h7 (h : Deep P m (l.map x).prod) : Deep P m (x a * (l.map x).prod) := by
      rw [Deep, body_mul, coeff_mul]
      exact ⟨Ideal.mul_mem_left _ _ h.1, add_mem (Ideal.mul_mem_left _ _ h.2) (h6 h.1)⟩
    have h8 (h : body P.parity (x a) ∈ P.ideal) (h' : body P.parity (l.map x).prod ∈ P.ideal) :
        Deep P m (x a * (l.map x).prod) := by
      rw [Deep, body_mul, coeff_mul]
      exact ⟨h5 h, add_mem (h1 ▸ Ideal.mul_mem_mul h h2) (h6 h')⟩
    simp only [List.map_cons, List.prod_cons, List.mem_cons, body_mul, coeff_mul]
    refine ⟨add_mem (Ideal.mul_mem_left _ _ h2) (hr m _ (hx a)), ?_, ?_⟩
    · rintro ⟨i, rfl | hi, h⟩
      · exact h5 h
      · exact Ideal.mul_mem_left _ _ (h3 ⟨i, hi, h⟩)
    · rintro (⟨i, rfl | hi, h⟩ | ⟨i, rfl | hi, j, rfl | hj, hn, h, h'⟩)
      · rw [Deep, body_mul, coeff_mul]
        exact ⟨h5 h.1, add_mem (h1 ▸ Ideal.mul_mem_mul h.1 h2) (hr _ _ h.2)⟩
      · exact h7 (h4 (.inl ⟨i, hi, h⟩))
      · exact (hn rfl).elim
      · exact h8 h (h3 ⟨j, hj, h'⟩)
      · exact h8 h' (h3 ⟨i, hi, h⟩)
      · exact h7 (h4 (.inr ⟨i, hi, j, hj, hn, h, h'⟩))

/-- **The weight of a graph in the leading order.** If a functional which is zero on `I^(m+1)` is
not zero on the coefficient of `θ`, then no factor is of higher order, and at most one factor has
the constant part in the ideal. -/
theorem leading_weight {p : Module.Dual ℂ R} (hp : ∀ x ∈ P.ideal^(m+1), p x = 0) (hm : 0 < m)
    {n : ℕ} {f t : Fin n → ℕ} {c : Fin n → Ext P.parity} {l : ℕ}
    (hc : ∀ i, coeff P.parity (c i) ∈ P.ideal^m)
    (h0 : (p ∘ₗ coeff P.parity) (P.extend.hbar ^ l * collect f t c Finset.univ) ≠ 0) :
    (∀ i, ¬ Deep P m (c i)) ∧ ∀ i j, body P.parity (c i) ∈ P.ideal →
      body P.parity (c j) ∈ P.ideal → i = j := by
  have h1 (h : Deep P m ((indices Finset.univ).map c).prod) : False := by
    refine h0 (hp _ ?_)
    rw [show P.extend.hbar = base P.parity P.hbar from rfl, ← map_pow, coeff_mul, coeff_base,
      zero_mul, add_zero, collect, map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ h.2)
  have h2 (i) : i ∈ indices (Finset.univ : Finset (Fin n)) :=
    (mem_indices _ i).mpr (Finset.mem_univ i)
  have h3 := (prod_deep P c hm hc (indices Finset.univ)).2.2
  exact ⟨fun i hi => h1 (h3 (.inl ⟨i, h2 i, hi⟩)), fun i j hi hj => by_contra fun hn =>
    h1 (h3 (.inr ⟨i, h2 i, j, h2 j, hn, hi, hj⟩))⟩

end OddExtension

namespace Operator.PairingData

variable {β γ ν : Type} {H T : ℕ} (F : PairingData ν H T) (c : β → R) (Y : γ → JetWord ν H)
  (r : γ → R)

/-- If the coefficients of `z` are in `I^m`, the coefficient of `θ` in each coefficient of `f + θ z`
is in `I^m`. -/
theorem extendCoeff_order (hr : ∀ j, r j ∈ P.ideal^m) (i : β ⊕ γ) :
    coeff P.parity (F.extendCoeff P c Y r i) ∈ P.ideal^m := by
  rcases i with i | j
  · exact (coeff_base P.parity (c i)).symm ▸ zero_mem _
  · exact F.coeff_extendCoeff P c Y r j ▸ Submodule.smul_mem ((P.ideal^m).restrictScalars ℂ) _
      (map_ideal_power _ P.stable m _ (hr j))

/-- A coefficient of `f + θ z` is of higher order (`Deep`) if it comes from a coefficient of `f` in
`I` or from a coefficient of `z` in `I^(m+1)`. -/
theorem extendCoeff_deep (i : β ⊕ γ) (hi : Sum.elim (fun i => c i ∈ P.ideal)
    (fun j => r j ∈ P.ideal^(m+1)) i) : Deep P m (F.extendCoeff P c Y r i) := by
  rcases i with i | j
  · exact ⟨(body_base P.parity (c i)).symm ▸ hi, (coeff_base P.parity (c i)).symm ▸ zero_mem _⟩
  · exact ⟨F.extendCoeff_marked P c Y r j, F.coeff_extendCoeff P c Y r j ▸ Submodule.smul_mem
      ((P.ideal^(m+1)).restrictScalars ℂ) _ (map_ideal_power _ P.stable _ _ hi)⟩

end Operator.PairingData
end HTProof.Pairing
end
