module

public import HTProof.Analysis.FibreIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fibre integrals which do not depend on a complex parameter

Layer A of `SPEC.md`: no graph and no field appears here.

* `integral_eq_of_fderiv_param`: if the derivative of a function on `X × ℂ` in the parameter is
  a combination of its derivatives along two directions of `X`, and the function is dominated
  along `X`, then its integral over `X` does not depend on the parameter.
* `fderiv_expShift`: the derivative of `κ exp(u + w (c - g)) q` as a function of the point of
  `X` and of the parameter `w`, for functions `u`, `g`, `q` on `X × M` at a fixed point of `M`.
* `fderiv_expShift_param`: the hypothesis of the first statement for this function, if the
  derivative `D = ∂_{ξ₁} + i ∂_{ξ₂}` has `D u = 2 (c - g)` and `D g = D q = 0`.
-/

@[expose] public section

namespace HTProof

open MeasureTheory Complex

section Param

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] [FiniteDimensional ℝ X] {μ : Measure X} [μ.IsAddHaarMeasure]

/-- If the derivative in the parameter is a combination of derivatives along the fibre, the
integral along the fibre does not depend on the parameter. -/
theorem integral_eq_of_fderiv_param {Φ : X × ℂ → ℂ} (hdom : ∀ w, FibreDominated μ Φ w)
    (ξ₁ ξ₂ : X)
    (h : ∀ x w ζ, fderiv ℝ Φ (x, w) (0, ζ)
      = ζ / 2 * (fderiv ℝ Φ (x, w) (ξ₁, 0) + I * fderiv ℝ Φ (x, w) (ξ₂, 0)))
    (w w' : ℂ) : ∫ x, Φ (x, w) ∂μ = ∫ x, Φ (x, w') ∂μ := by
  have hd : Differentiable ℝ (fun w => ∫ x, Φ (x, w) ∂μ) := fun w =>
    (hdom w).hasFDerivAt_integral.differentiableAt
  refine is_const_of_fderiv_eq_zero hd (fun w₀ => ?_) w w'
  refine ContinuousLinearMap.ext fun ζ => ?_
  rw [(hdom w₀).fderiv_integral_apply ζ]
  simp only [h]
  rw [integral_const_mul,
    integral_add ((hdom w₀).integrable_fderiv_apply _)
      (((hdom w₀).integrable_fderiv_apply _).const_mul I),
    integral_const_mul, (hdom w₀).integral_fderiv_fibre, (hdom w₀).integral_fderiv_fibre]
  simp

end Param

section Calculus

variable {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup M]
  [NormedSpace ℝ M]

/-- The derivative of `κ exp(u + w (c - g)) q` in the point of `X` and the parameter `w`. -/
theorem fderiv_expShift {u g q : X × M → ℂ} {x : X} {t : M}
    (hu : DifferentiableAt ℝ u (x, t)) (hg : DifferentiableAt ℝ g (x, t))
    (hq : DifferentiableAt ℝ q (x, t)) (κ c w : ℂ) (d : X × ℂ) :
    fderiv ℝ (fun p : X × ℂ => κ * exp (u (p.1, t) + p.2 * (c - g (p.1, t))) * q (p.1, t))
        (x, w) d
      = κ * exp (u (x, t) + w * (c - g (x, t)))
        * (fderiv ℝ q (x, t) (d.1, 0)
          + q (x, t) * (fderiv ℝ u (x, t) (d.1, 0) - w * fderiv ℝ g (x, t) (d.1, 0)
            + (c - g (x, t)) * d.2)) := by
  have hρ : HasFDerivAt (fun p : X × ℂ => ((p.1, t) : X × M))
      ((ContinuousLinearMap.fst ℝ X ℂ).prod (0 : X × ℂ →L[ℝ] M)) (x, w) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_const t _)
  have hu' : HasFDerivAt (fun p : X × ℂ => u (p.1, t)) _ (x, w) :=
    hu.hasFDerivAt.comp (x, w) hρ
  have hg' : HasFDerivAt (fun p : X × ℂ => g (p.1, t)) _ (x, w) :=
    hg.hasFDerivAt.comp (x, w) hρ
  have hq' : HasFDerivAt (fun p : X × ℂ => q (p.1, t)) _ (x, w) :=
    hq.hasFDerivAt.comp (x, w) hρ
  have hs : HasFDerivAt (fun p : X × ℂ => p.2) (ContinuousLinearMap.snd ℝ X ℂ) (x, w) :=
    hasFDerivAt_snd
  have he : HasFDerivAt (fun p : X × ℂ => u (p.1, t) + p.2 * (c - g (p.1, t))) _ (x, w) :=
    hu'.add (hs.mul (hg'.const_sub c))
  have hΦ : HasFDerivAt
      (fun p : X × ℂ => κ * exp (u (p.1, t) + p.2 * (c - g (p.1, t))) * q (p.1, t)) _ (x, w) :=
    (he.cexp.const_mul κ).mul hq'
  rw [hΦ.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    zero_apply, neg_apply, smul_eq_mul]
  ring

/-- The derivative of `κ exp(u + w (c - g)) q` in the parameter is a combination of its
derivatives along `ξ₁` and `ξ₂`, if `D = ∂_{ξ₁} + i ∂_{ξ₂}` has `D u = 2 (c - g)` and
`D g = D q = 0`. -/
theorem fderiv_expShift_param {u g q : X × M → ℂ} {x : X} {t : M}
    (hu : DifferentiableAt ℝ u (x, t)) (hg : DifferentiableAt ℝ g (x, t))
    (hq : DifferentiableAt ℝ q (x, t)) (κ c w ζ : ℂ) (ξ₁ ξ₂ : X)
    (hDu : fderiv ℝ u (x, t) (ξ₁, 0) + I * fderiv ℝ u (x, t) (ξ₂, 0) = 2 * (c - g (x, t)))
    (hDg : fderiv ℝ g (x, t) (ξ₁, 0) + I * fderiv ℝ g (x, t) (ξ₂, 0) = 0)
    (hDq : fderiv ℝ q (x, t) (ξ₁, 0) + I * fderiv ℝ q (x, t) (ξ₂, 0) = 0) :
    fderiv ℝ (fun p : X × ℂ => κ * exp (u (p.1, t) + p.2 * (c - g (p.1, t))) * q (p.1, t))
        (x, w) (0, ζ)
      = ζ / 2 * (fderiv ℝ
            (fun p : X × ℂ => κ * exp (u (p.1, t) + p.2 * (c - g (p.1, t))) * q (p.1, t))
            (x, w) (ξ₁, 0)
          + I * fderiv ℝ
            (fun p : X × ℂ => κ * exp (u (p.1, t) + p.2 * (c - g (p.1, t))) * q (p.1, t))
            (x, w) (ξ₂, 0)) := by
  rw [fderiv_expShift hu hg hq κ c w (0, ζ), fderiv_expShift hu hg hq κ c w (ξ₁, 0),
    fderiv_expShift hu hg hq κ c w (ξ₂, 0)]
  simp only [Prod.mk_zero_zero, map_zero, mul_zero, add_zero, zero_add, sub_zero]
  linear_combination (-(ζ / 2) * (κ * exp (u (x, t) + w * (c - g (x, t))))) * hDq
    + (-(ζ / 2) * (κ * exp (u (x, t) + w * (c - g (x, t)))) * q (x, t)) * hDu
    + (ζ / 2 * (κ * exp (u (x, t) + w * (c - g (x, t)))) * q (x, t) * w) * hDg

end Calculus

end HTProof
