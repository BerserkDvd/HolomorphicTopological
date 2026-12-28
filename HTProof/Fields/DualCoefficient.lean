module

public import HTProof.Fields.DualParameter

/-!
# The coefficient of the product of two new odd parameters

Layer F, for statement D5 of `SPEC.md`. We add two odd parameters `θ₁` and `θ₂` to an
algebra of parameters `R`. The coefficient of `θ₁ θ₂` is a linear map to `R`
(`Parameters.dualCoeff`).

* `Parameters.dual_divides`: an element with coefficients in `R[θ₁, θ₂]` which is zero for `θ₁ = 0`
  and for `θ₂ = 0` is the product of `θ₁ θ₂` and an element with coefficients in `R`.
* `Quantum.Change.twice`: a change of the parameters gives a change of the parameters with two new
  odd elements. It preserves `θ₁ θ₂` (`Quantum.Change.twice_dual`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open TensorProduct OddExtension
open Quantum (Change)

variable {R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] {M : Type} [AddCommGroup M]
  [Module ℂ M]

namespace Parameters

variable (P : Parameters R)

/-- **The coefficient of `θ₁ θ₂`.** -/
def dualCoeff : Ext P.extend.parity →ₗ[ℂ] R := (coeff P.parity).comp (coeff P.extend.parity)

/-- The product `θ₁ θ₂` is zero if one of the two parameters is zero. -/
theorem forget_dual : (Change.forget P.extend).alg P.dual = 0 ∧
    (Change.forget P).prolong.alg P.dual = 0 := by
  refine ⟨body_mark _ _, ((Change.forget P).prolong_mark _).trans ?_⟩
  have h1 : (Change.forget P).alg (gen P.parity) = 0 := by
    have h2 : gen P.parity = mark P.parity 1 := by
      change _ = base P.parity 1 * gen P.parity
      rw [map_one, one_mul]
    rw [h2]
    exact body_mark _ _
  rw [h1, map_zero]

/-- The square of the parameter `θ₁ θ₂` is zero. -/
theorem dual_mul_self : P.dual * P.dual = 0 := (pow_two _).symm.trans P.dual_square

/-- **Elements which are zero for `θ₁ = 0` and for `θ₂ = 0`** are products with `θ₁ θ₂`. -/
theorem dual_divides {X : M ⊗[ℂ] Ext P.extend.parity}
    (h₁ : (Change.forget P.extend).alg.toLinearMap.lTensor M X = 0)
    (h₂ : (Change.forget P).prolong.alg.toLinearMap.lTensor M X = 0) :
    X = coeffMul _ P.dual
    (P.dualInclusion.alg.toLinearMap.lTensor M (P.dualCoeff.lTensor M X)) := by
  have h3 : (mark P.extend.parity).lTensor M ((coeff P.extend.parity).lTensor M X) = X := by
    have h := split_tensor P.extend.parity X
    rwa [show (body P.extend.parity).lTensor M X = 0 from h₁, map_zero, zero_add] at h
  have h4 : (body P.parity).lTensor M ((coeff P.extend.parity).lTensor M X) = 0 := by
    have h := congrArg ((coeff P.parity).lTensor M) h₂
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp] at h
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← h]
    exact congrArg (fun l : Ext P.extend.parity →ₗ[ℂ] R => l.lTensor M X)
      (LinearMap.ext fun a => ((Change.forget P).coeff_prolong a).symm)
  have h5 := split_tensor P.parity ((coeff P.extend.parity).lTensor M X)
  rw [h4, map_zero, zero_add] at h5
  have h6 := P.dual_tensor (P.dualCoeff.lTensor M X)
  have h7 : (coeff P.parity).lTensor M ((coeff P.extend.parity).lTensor M X) =
      P.dualCoeff.lTensor M X := (LinearMap.lTensor_comp_apply _ _ _ _).symm
  rw [h7] at h5
  rw [h5, h3] at h6
  refine h6.symm.trans (congrArg (coeffMul _ P.dual) ?_)
  exact (LinearMap.lTensor_comp_apply _ _ _ _).symm

end Parameters

namespace Quantum.Change

variable {P : Parameters R} {Q : Parameters V} (f : Change P Q)

/-- **The change of the parameters with two new odd elements.** -/
def twice : Change P.extend.extend Q.extend.extend := f.prolong.prolong

/-- The parameter `θ₁ θ₂` is preserved. -/
theorem twice_dual : f.twice.alg P.dual = Q.dual := by
  have h1 : f.prolong.alg (gen P.parity) = gen Q.parity := by
    have h2 (S : Type) [Ring S] [Algebra ℂ S] (T : Parameters S) : gen T.parity =
        mark T.parity 1 := by
      change _ = base T.parity 1 * gen T.parity
      rw [map_one, one_mul]
    rw [h2, h2]
    exact (f.prolong_mark 1).trans (congrArg _ (map_one f.alg))
  exact (f.prolong.prolong_mark _).trans (congrArg _ h1)

end Quantum.Change

end HTProof.Pairing
end
