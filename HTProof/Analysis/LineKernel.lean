module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Basic.Sign.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The propagator of a line, integrated over its time

Layer A of `SPEC.md`: no graph and no field appears here.

The propagator of a line is the one-form `π^(-1/2) exp(-s²) ds` with `s = x / √v`, where `x` is the
position and `v` the time. `lineKernel x v` is its component along `dv`. For fixed `x` its integral
over the times is

  `∫_0^∞ lineKernel x v dv = -(1/2) sign x`   (`integral_lineKernel`),

because `s` runs from `±∞` to `0`. It converges absolutely, and the integral of the absolute value
is `1/2` for `x ≠ 0` (`integral_abs_lineKernel`). Hence the integral over the time of a line can be
exchanged with any other absolutely convergent integral (`integral_mul_lineKernel`).
-/

@[expose] public section

namespace HTProof

open MeasureTheory Real Set

/-- The component along `dv` of the propagator `π^(-1/2) exp(-x²/v) d(x/√v)` of a line. -/
noncomputable def lineKernel (x v : ℝ) : ℝ :=
  -(x / (2 * v ^ (3/2 : ℝ))) * π ^ (-(1/2) : ℝ) * exp (-x^2 / v)

/-- The same with square roots. -/
theorem lineKernel_eq_sqrt (x : ℝ) {v : ℝ} (hv : 0 < v) :
    lineKernel x v = -(x / (2 * v * √v)) * (√π)⁻¹ * exp (-(x / √v)^2) := by
  have h1 : v ^ (3/2 : ℝ) = v * √v := by
    rw [sqrt_eq_rpow, ← rpow_one_add' hv.le (by norm_num)]
    norm_num
  rw [lineKernel, h1, rpow_neg pi_pos.le, ← sqrt_eq_rpow, div_pow, sq_sqrt hv.le, neg_div,
    mul_assoc 2]

/-- In the variable `y = v^(-1/2)` this is a Gaussian. -/
private theorem lineKernel_inverse (x : ℝ) {v : ℝ} (hv : 0 < v) :
    (|(-(1/2) : ℝ)| * v ^ ((-(1/2) : ℝ) - 1)) •
      (π ^ (-(1/2) : ℝ) * (-x * exp (-x^2 * (v ^ (-(1/2) : ℝ))^2))) = lineKernel x v := by
  have h1 : (v ^ (-(1/2) : ℝ))^2 = v⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hv.le, ← rpow_neg_one]
    norm_num
  have h2 : v ^ ((-(1/2) : ℝ) - 1) = (v ^ (3/2 : ℝ))⁻¹ := by
    rw [← rpow_neg hv.le]
    norm_num
  rw [lineKernel, h1, h2, smul_eq_mul, div_eq_mul_inv (-x^2), abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  field_simp

/-- The integral over the time of a line converges absolutely. -/
theorem lineKernel_integrable (x : ℝ) : IntegrableOn (lineKernel x) (Ioi 0) := by
  refine IntegrableOn.congr_fun ?_ (fun v hv => lineKernel_inverse x hv) measurableSet_Ioi
  refine (integrableOn_Ioi_comp_rpow_iff (fun y => π ^ (-(1/2) : ℝ) * (-x * exp (-x^2 * y^2)))
    (p := -(1/2)) (by norm_num)).mpr ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (((integrable_exp_neg_mul_sq (by positivity : 0 < x^2)).const_mul _).const_mul
      _).integrableOn

/-- **The propagator of a line, integrated over its time**, is minus half the sign of the
position. -/
theorem integral_lineKernel (x : ℝ) :
    ∫ v in Ioi (0 : ℝ), lineKernel x v = -(1/2) * (SignType.sign x : ℝ) := by
  rw [← setIntegral_congr_fun measurableSet_Ioi fun v hv => lineKernel_inverse x hv,
    integral_comp_rpow_Ioi (fun y => π ^ (-(1/2) : ℝ) * (-x * exp (-x^2 * y^2)))
      (p := -(1/2)) (by norm_num), integral_const_mul, integral_const_mul, integral_gaussian_Ioi,
    sqrt_div pi_pos.le, sqrt_sq_eq_abs, rpow_neg pi_pos.le, ← sqrt_eq_rpow]
  have hp : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, sign_neg hx]
    have := hx.ne
    field_simp
    simp
  · simp
  · rw [abs_of_pos hx, sign_pos hx]
    field_simp
    simp

theorem abs_lineKernel (x : ℝ) {v : ℝ} (hv : 0 < v) : |lineKernel x v| = -lineKernel |x| v := by
  unfold lineKernel
  rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (exp_pos _),
    abs_of_pos (by positivity : 0 < 2 * v ^ (3/2 : ℝ)),
    abs_of_pos (by positivity : 0 < π ^ (-(1/2) : ℝ)), sq_abs]
  ring

/-- The integral of the absolute value is `1/2`, except at `x = 0`. -/
theorem integral_abs_lineKernel {x : ℝ} (hx : x ≠ 0) :
    ∫ v in Ioi (0 : ℝ), |lineKernel x v| = 1/2 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun v hv => abs_lineKernel x hv, integral_neg,
    integral_lineKernel, sign_pos (abs_pos.mpr hx)]
  simp

theorem measurable_lineKernel : Measurable fun p : ℝ × ℝ => lineKernel p.1 p.2 := by
  unfold lineKernel
  fun_prop

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {A : Z → ℂ}
  (hA : Integrable A μ) {x : Z → ℝ} (hx : Measurable x)

include hA hx

/-- An integrable function of other variables times the propagator of a line is integrable over
these variables and the time of the line. -/
theorem integrable_mul_lineKernel :
    Integrable (fun p : Z × ℝ => A p.1 * (lineKernel (x p.1) p.2 : ℂ))
      (μ.prod (volume.restrict (Ioi 0))) := by
  have hm : AEStronglyMeasurable (fun p : Z × ℝ => A p.1 * (lineKernel (x p.1) p.2 : ℂ))
      (μ.prod (volume.restrict (Ioi 0))) :=
    hA.aestronglyMeasurable.comp_fst.mul (Complex.measurable_ofReal.comp
      (measurable_lineKernel.comp ((hx.comp measurable_fst).prodMk
        measurable_snd))).aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨.of_forall fun z =>
    (Integrable.ofReal (𝕜 := ℂ) (lineKernel_integrable (x z))).const_mul (A z), ?_⟩
  refine (hA.norm.const_mul (1/2)).mono' hm.norm.integral_prod_right' (.of_forall fun z => ?_)
  simp only [norm_mul, Complex.norm_real, norm_eq_abs, integral_const_mul]
  rcases eq_or_ne (x z) 0 with h0 | h0
  · simp [h0, lineKernel]
  · rw [integral_abs_lineKernel h0, abs_norm, abs_of_pos (by norm_num : (0 : ℝ) < 1/2), mul_comm]

/-- **Fubini for the time of a line.** Under an absolutely convergent integral the propagator of a
line, integrated over its time, is the factor `-(1/2) sign x`. -/
theorem integral_mul_lineKernel [SFinite μ] :
    ∫ v in Ioi (0 : ℝ), ∫ z, A z * lineKernel (x z) v ∂μ =
      ∫ z, A z * (-(1/2) * (SignType.sign (x z) : ℝ) : ℝ) ∂μ := by
  rw [← integral_integral_swap (f := fun z v => A z * (lineKernel (x z) v : ℂ))
    (integrable_mul_lineKernel hA hx)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [integral_const_mul, integral_complex_ofReal, integral_lineKernel]

end HTProof
