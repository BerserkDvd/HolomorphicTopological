module

public import HTProof.Analysis.TensorCoefficients
public import HTProof.Fields.EvenParameter
public import HTProof.Fields.QuantumOddSum

/-!
# The value of the new odd parameter

Layer F, for statement D5 of `SPEC.md`. Let `f` be a change of the parameters from `P` to
`Q`, and let `η` be a small odd parameter of `Q`. Then there is a change of the parameters from `P`
with a new odd parameter `θ` to `Q` which extends `f` and maps `θ` to `η`
(`Quantum.Change.evaluate`). So identities with new odd parameters hold for all small odd
parameters.

`rightMul M η` is the multiplication of the coefficients of an element of `M ⊗ R` by a parameter `η`
from the right. The new odd parameter can be cancelled as a factor of elements with the given
parameters (`Parameters.theta_cancel_right`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open TensorProduct OddExtension
open Quantum (Change)

variable {R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] {P : Parameters R}
  {Q : Parameters V} {M : Type} [AddCommGroup M] [Module ℂ M]

/-! ### The change of the parameters -/

/-- A small odd parameter. -/
def Parameters.IsSmallOdd (P : Parameters R) (η : R) : Prop := η ∈ P.ideal ∧ P.parity η = -η

/-- The square of an odd parameter is zero. -/
theorem Parameters.odd_square {η : R} (hη : P.parity η = -η) : η * η = 0 := by
  have h1 := Quantum.odd_move hη η
  rw [hη, neg_mul] at h1
  have h2 : (2 : ℂ) • (η * η) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

namespace Quantum.Change

variable (f : Change P Q) {η : V} (hη : Q.IsSmallOdd η)

include hη in
/-- The value `f(a) + f(b) η` of `a + b θ` is multiplicative. -/
theorem evaluate_mul (x y : Ext P.parity) : f.alg (body P.parity (x * y)) +
    f.alg (coeff P.parity (x * y)) * η = (f.alg (body P.parity x) + f.alg (coeff P.parity x) * η) *
      (f.alg (body P.parity y) + f.alg (coeff P.parity y) * η) := by
  have h1 (r : R) : η * f.alg r = f.alg (P.parity r) * η := by
    rw [Quantum.odd_move hη.2, f.graded]
  have h2 (b d : R) : f.alg b * η * (f.alg d * η) = 0 := by
    rw [mul_assoc, ← mul_assoc η, h1, mul_assoc _ η, Parameters.odd_square hη.2, mul_zero, mul_zero]
  have h3 (b c : R) : f.alg b * η * f.alg c = f.alg b * f.alg (P.parity c) * η := by
    rw [mul_assoc, h1, mul_assoc]
  rw [body_mul, coeff_mul, map_mul, map_add, map_mul, map_mul, mul_add, add_mul, add_mul, add_mul,
    h2, h3, add_zero, mul_assoc _ (f.alg (coeff P.parity y)) η, add_assoc, add_comm (_ * η)]

/-- **The value of the new odd parameter** `θ`: the change of the parameters which extends `f` and
maps `θ` to a small odd parameter `η`. -/
def evaluate : Change P.extend Q where
  alg :=
    { toFun := fun x => f.alg (body P.parity x) + f.alg (coeff P.parity x) * η
      map_zero' := by simp only [map_zero, zero_mul, add_zero]
      map_one' := by rw [body_one, coeff_one, map_one, map_zero, zero_mul, add_zero]
      map_add' := fun x y => by
        rw [map_add, map_add, map_add, map_add, add_mul]
        abel
      map_mul' := f.evaluate_mul hη
      commutes' := fun z => by
        rw [← (base P.parity).commutes, body_base, coeff_base, map_zero, zero_mul, add_zero,
          AlgHom.commutes] }
  ideal x hx := add_mem (f.ideal _ hx) (Ideal.mul_mem_left _ _ hη.1)
  graded x := by
    change Q.parity (f.alg (body P.parity x) + f.alg (coeff P.parity x) * η) =
      f.alg (body P.parity (parity P.parity x)) + f.alg (coeff P.parity (parity P.parity x)) * η
    rw [map_add, map_mul, f.graded, f.graded, hη.2, body_parity, coeff_parity, map_neg, neg_mul,
      mul_neg]
  hbar := by
    change f.alg (body P.parity (base P.parity P.hbar)) +
      f.alg (coeff P.parity (base P.parity P.hbar)) * η = _
    rw [body_base, coeff_base, map_zero, zero_mul, add_zero, f.hbar]

/-- The value on the given parameters. -/
theorem evaluate_base (r : R) : (f.evaluate hη).alg (base P.parity r) = f.alg r := by
  change f.alg (body P.parity (base P.parity r)) + f.alg (coeff P.parity (base P.parity r)) * η = _
  rw [body_base, coeff_base, map_zero, zero_mul, add_zero]

/-- The value on `r θ`. -/
theorem evaluate_mark (r : R) : (f.evaluate hη).alg (mark P.parity r) = f.alg r * η := by
  change f.alg (body P.parity (mark P.parity r)) + f.alg (coeff P.parity (mark P.parity r)) * η = _
  rw [body_mark, coeff_mark, map_zero, zero_add]

end Quantum.Change

/-! ### Multiplication from the right -/

variable (M) in
/-- **The multiplication of the coefficients by a parameter `η` from the right.** -/
def rightMul (η : R) : M ⊗[ℂ] R →ₗ[ℂ] M ⊗[ℂ] R := (LinearMap.mulRight ℂ η).lTensor M

/-- The multiplication from the right on `m ⊗ r`. -/
theorem rightMul_tmul (η : R) (m : M) (r : R) : rightMul M η (m ⊗ₜ[ℂ] r) = m ⊗ₜ[ℂ] (r * η) := rfl

/-- Two multiplications from the right. -/
theorem rightMul_mul (η η' : R) (X : M ⊗[ℂ] R) :
    rightMul M η' (rightMul M η X) = rightMul M (η * η') X := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => rw [map_add, map_add, map_add, hX, hY]
  | tmul m r => rw [rightMul_tmul, rightMul_tmul, rightMul_tmul, mul_assoc]

/-- The multiplication by an even parameter from the right and from the left. -/
theorem rightMul_even {q : R} (hq : P.parity q = q) (X : M ⊗[ℂ] R) :
    rightMul M q X = coeffMul M q X := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => rw [map_add, map_add, hX, hY]
  | tmul m r => rw [rightMul_tmul, coeffMul_tmul, (P.commute_even hq r).eq]

/-! ### Cancellation -/

namespace Parameters

variable (P)

/-- The new odd parameter `θ` is small and odd. -/
theorem theta_smallOdd : P.extend.IsSmallOdd (gen P.parity) := by
  refine ⟨?_, parity_gen _⟩
  have h1 : gen P.parity = mark P.parity 1 := by
    change _ = base P.parity 1 * gen P.parity
    rw [map_one, one_mul]
  change body P.parity (gen P.parity) ∈ P.ideal
  rw [h1, body_mark]
  exact zero_mem _

/-- **The new odd parameter can be cancelled** as a factor from the right: `X θ = 0` implies `X = 0`
for elements `X` with the given parameters. -/
theorem theta_cancel_right {X : M ⊗[ℂ] R} (h : rightMul M (gen P.parity)
    ((Quantum.inclusion P).alg.toLinearMap.lTensor M X) = 0) : X = 0 := by
  have h1 : rightMul M (gen P.parity) ((Quantum.inclusion P).alg.toLinearMap.lTensor M X) =
      (mark P.parity).lTensor M X := by
    rw [rightMul, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rfl
  rw [← coeff_mark_tensor P.parity X, ← h1, h, map_zero]

end Parameters

/-! ### Changes of the parameters -/

/-- The multiplication from the right and a change of the parameters. -/
theorem Quantum.Change.rightMul_change (f : Change P Q) (η : R) (X : M ⊗[ℂ] R) :
    f.alg.toLinearMap.lTensor M (rightMul M η X) =
      rightMul M (f.alg η) (f.alg.toLinearMap.lTensor M X) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => rw [map_add, map_add, map_add, map_add, hX, hY]
  | tmul m r =>
    rw [LinearMap.lTensor_tmul, rightMul_tmul, rightMul_tmul, LinearMap.lTensor_tmul]
    exact congrArg (m ⊗ₜ[ℂ] ·) (map_mul f.alg r η)

/-- The composition of two changes of the parameters on elements of `M ⊗ R`. -/
theorem Quantum.Change.compose_tensor {W : Type} [Ring W] [Algebra ℂ W] {Q' : Parameters W}
    (f : Change P Q) (g : Change Q Q') (X : M ⊗[ℂ] R) :
    (Deformation.compose f g).alg.toLinearMap.lTensor M X =
      g.alg.toLinearMap.lTensor M (f.alg.toLinearMap.lTensor M X) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => rw [map_add, map_add, map_add, hX, hY]
  | tmul m r => rfl

end HTProof.Pairing
end
