module

public import HTProof.Examples.Quivers.Theories

/-!
# The anomaly of a quiver gauge theory on `ℂ`

Layer D, an example for M2 of `SPEC.md`, section 8. For `H = 1` the anomaly of `Values.lean` is

  `∑_γ ([∂c_γ c_γ] ⊗ ν_γ - [∂c_γ] [c_γ]) - ½ ∑_i ([∂c_t c_t] ⊗ ν_s - 2 [∂c_s] [c_t] + [∂c_s c_s] ⊗ ν_t)`

(`anomaly_curve`), where `s` and `t` are the two nodes of the arrow `i`, and `c_f = 0` for a flavour node `f`. For one
gauge node with `|μ'|` matter fields in the adjoint representation and `|φ|` quarks for each flavour it is

  `(1 - |μ'|) ([∂c c] ⊗ ν - [∂c] [c]) - ½ |φ| [∂c c] ⊗ ν_f`   (`anomaly_quarks`).

All terms come from graphs with one loop. A loop of a field with two types of indices has two index lines. If both
letters are on the same line, the other line is closed and gives a variable `ν`. If they are on different lines, the
result is a product of two words.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Equiv (Perm)
open Strings Pairing Pairing.Operator TensorProduct
open scoped Classical

variable {Γ F μ : Type}

/-- The letter `∂c_γ` for `H = 1`. -/
abbrev gradientLetter (γ : Γ) : Jet ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) 1 := ghostLetter γ (Pi.single 0 1)

variable (Γ F μ) in
/-- The interaction `[∂c c]` at a node. It is zero at a flavour node. -/
def single (c : Γ ⊕ F) : Classes (free Γ μ 1 0).odd 1 :=
  Sum.elim (fun γ => wordsClass Γ μ 0 [[gradientLetter γ, ghostLetter γ 0]]) (fun _ => 0) c

variable (Γ F μ) in
/-- The interaction `[∂c] [c]` for two nodes. It is zero if one of them is a flavour node. -/
def double (c d : Γ ⊕ F) : Classes (free Γ μ 1 0).odd 1 :=
  Sum.elim (fun γ => Sum.elim (fun γ' => wordsClass Γ μ 0 [[gradientLetter γ], [ghostLetter γ' 0]]) (fun _ => 0) d)
    (fun _ => 0) c

theorem orders_curve (π : Perm (Fin 1)) : List.ofFn (gradientOrders π) = [Pi.single 0 1, 0] := by
  have h0 : gradientOrders π 0 = Pi.single 0 1 := by
    rw [gradientOrders, show (0 : Fin 2) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc, Subsingleton.elim (π 0) 0]
  have h1 : gradientOrders π 1 = 0 := by
    rw [gradientOrders, show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  rw [← h0, ← h1]
  rfl

theorem pairWords_zero (c d : Γ ⊕ F) :
    pairWords Γ F μ 1 0 c d = single Γ F μ d ⊗ₜ[ℂ] MvPolynomial.X (some c) := by
  rw [pairWords, Fintype.sum_unique, orders_curve]
  change (wordClass (free Γ μ 1 0).odd 1).rTensor _ (((Perm.sign (1 : Perm (Fin 1)) : ℤ) : ℂ) •
    (nodeWord Γ F μ [] c * nodeWord Γ F μ [Pi.single 0 1, 0] d)) = _
  rw [Perm.sign_one, Units.val_one, Int.cast_one, one_smul, nodeWord, nodeWord, ite_eq_left rfl,
    ite_eq_right (List.cons_ne_nil _ _), single]
  rcases d with γ | f
  · rw [Sum.elim_inl, Sum.elim_inl, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.rTensor_tmul,
      wordsClass, wordProduct_cons, wordProduct_nil, mul_one]
    rfl
  · rw [Sum.elim_inr, Sum.elim_inr, mul_zero, map_zero, zero_tmul]

theorem pairWords_one (c d : Γ ⊕ F) : pairWords Γ F μ 1 1 c d = double Γ F μ c d ⊗ₜ[ℂ] 1 := by
  rw [pairWords, Fintype.sum_unique, orders_curve]
  change (wordClass (free Γ μ 1 0).odd 1).rTensor _ (((Perm.sign (1 : Perm (Fin 1)) : ℤ) : ℂ) •
    (nodeWord Γ F μ [Pi.single 0 1] c * nodeWord Γ F μ [0] d)) = _
  rw [Perm.sign_one, Units.val_one, Int.cast_one, one_smul, nodeWord, nodeWord, ite_eq_right (List.cons_ne_nil _ _),
    ite_eq_right (List.cons_ne_nil _ _), double]
  rcases c with γ | f
  · rcases d with γ' | f
    · rw [Sum.elim_inl, Sum.elim_inl, Sum.elim_inl, Sum.elim_inl, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        LinearMap.rTensor_tmul, wordsClass, wordProduct_cons, wordProduct_cons, wordProduct_nil, mul_one]
      rfl
    · rw [Sum.elim_inr, mul_zero, map_zero, Sum.elim_inl, Sum.elim_inr, zero_tmul]
  · rw [Sum.elim_inr, Sum.elim_inr, zero_mul, map_zero, zero_tmul]

theorem pairWords_two (c d : Γ ⊕ F) :
    pairWords Γ F μ 1 2 c d = single Γ F μ c ⊗ₜ[ℂ] MvPolynomial.X (some d) := by
  rw [pairWords, Fintype.sum_unique, orders_curve]
  change (wordClass (free Γ μ 1 0).odd 1).rTensor _ (((Perm.sign (1 : Perm (Fin 1)) : ℤ) : ℂ) •
    (nodeWord Γ F μ [Pi.single 0 1, 0] c * nodeWord Γ F μ [] d)) = _
  rw [Perm.sign_one, Units.val_one, Int.cast_one, one_smul, nodeWord, nodeWord, ite_eq_left rfl,
    ite_eq_right (List.cons_ne_nil _ _), single]
  rcases c with γ | f
  · rw [Sum.elim_inl, Sum.elim_inl, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.rTensor_tmul,
      wordsClass, wordProduct_cons, wordProduct_nil, mul_one]
    rfl
  · rw [Sum.elim_inr, Sum.elim_inr, zero_mul, map_zero, zero_tmul]

variable [Fintype Γ] [Fintype μ] (a : Types μ (Γ ⊕ F))

/-- **The anomaly for `H = 1`.** -/
theorem anomaly_curve : anomaly a (H := 1) =
    ∑ γ : Γ, (single Γ F μ (.inl γ) ⊗ₜ[ℂ] MvPolynomial.X (some (.inl γ)) - double Γ F μ (.inl γ) (.inl γ) ⊗ₜ[ℂ] 1) -
      (2 : ℂ)⁻¹ • ∑ i, (single Γ F μ (a.tgt i) ⊗ₜ[ℂ] MvPolynomial.X (some (a.src i)) -
        (2 : ℂ) • double Γ F μ (a.src i) (a.tgt i) ⊗ₜ[ℂ] 1 +
          single Γ F μ (a.src i) ⊗ₜ[ℂ] MvPolynomial.X (some (a.tgt i))) := by
  rw [anomaly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [pairWords_zero, show 1 + 1 = 2 from rfl, pairWords_one, pairWords_two,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  norm_num
  module

/-! ## One gauge group -/

/-- **Gauge theory of `𝔤𝔩_N` on `ℂ`** with `|μ'|` matter fields in the adjoint representation and `|φ|` quarks for each
flavour: the anomaly is `(1 - |μ'|) ([∂c c] ⊗ ν - [∂c] [c]) - ½ |φ| [∂c c] ⊗ ν_f`. -/
theorem anomaly_quarks (μ' φ : Type) [Fintype μ'] [Fintype φ] : anomaly (adjointsAndQuarks μ' φ) (H := 1) =
    (1 - Fintype.card μ' : ℂ) • (single Unit Unit (μ' ⊕ φ) (.inl ()) ⊗ₜ[ℂ] MvPolynomial.X (some (.inl ())) -
      double Unit Unit (μ' ⊕ φ) (.inl ()) (.inl ()) ⊗ₜ[ℂ] 1) -
        (Fintype.card φ / 2 : ℂ) • single Unit Unit (μ' ⊕ φ) (.inl ()) ⊗ₜ[ℂ] MvPolynomial.X (some (.inr ())) := by
  have h1 : single Unit Unit (μ' ⊕ φ) (.inr ()) = 0 := rfl
  have h2 : double Unit Unit (μ' ⊕ φ) (.inl ()) (.inr ()) = 0 := rfl
  rw [anomaly_curve, Fintype.sum_unique, Fintype.sum_sum_type]
  simp only [adjointsAndQuarks, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, h1, h2, zero_tmul,
    smul_zero, sub_zero, zero_add, ← Nat.cast_smul_eq_nsmul ℂ]
  change _ = (1 - Fintype.card μ' : ℂ) • (single Unit Unit (μ' ⊕ φ) (.inl default) ⊗ₜ[ℂ] _ - _) - _
  module

end HTProof.Uniform.Quiver
end
