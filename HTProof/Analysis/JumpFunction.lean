module

public import HTProof.Analysis.LineKernel
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The jump function

Layer A of `SPEC.md`: no graph and no field appears here. It is used for statement D13.

For a scale `L > 0` and a real number `u` let

  `halfErf L u = ½ erf(u/√L)`  and  `jump L u = ½ sign u - ½ erf(u/√L)`.

The function `jump L` is smooth away from `u = 0`, with the derivative `jumpSlope L`. At `u = 0` it
jumps by one, and its value there is zero. It is measurable and bounded by `1/2`
(`measurable_jump`, `abs_jump_le`).

The propagator of a line, `lineKernel`, integrated over its time up to `L` is `-jump L`
(`integral_lineKernel_jump`), because `½ erf(u/√v)` is a primitive in the time `v`. This integral
may be exchanged with any other absolutely convergent integral (`integral_mul_jump`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory Set Filter Topology

/-- The function `½ erf(u/√L)`. -/
def halfErf (L u : ℝ) : ℝ := (√Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(u/√L), Real.exp (-s^2)

/-- The function `½ sign u - ½ erf(u/√L)`. -/
def jump (L u : ℝ) : ℝ := (SignType.sign u : ℝ)/2 - halfErf L u

/-- The derivative of `jump L` away from zero. -/
def jumpSlope (L u : ℝ) : ℝ := -(√(Real.pi*L))⁻¹ * Real.exp (-u^2/L)

theorem hasDerivAt_gaussPrimitive (w : ℝ) :
    HasDerivAt (fun w : ℝ => ∫ s in (0 : ℝ)..w, Real.exp (-s^2)) (Real.exp (-w^2)) w :=
  (Continuous.integral_hasStrictDerivAt (by fun_prop) 0 _).hasDerivAt

theorem continuous_gaussPrimitive : Continuous fun w : ℝ => ∫ s in (0 : ℝ)..w, Real.exp (-s^2) :=
  continuous_iff_continuousAt.mpr fun w => (hasDerivAt_gaussPrimitive w).continuousAt

/-- The derivative of `½ erf(u/√L)` in `u` is minus the one of the jump. -/
theorem hasDerivAt_halfErf {L : ℝ} (hL : 0 < L) (u : ℝ) :
    HasDerivAt (halfErf L) (-jumpSlope L u) u := by
  refine (((hasDerivAt_gaussPrimitive _).comp u ((hasDerivAt_id' u).div_const (√L))).const_mul
    (√Real.pi)⁻¹).congr_deriv ?_
  rw [jumpSlope, Real.sqrt_mul Real.pi_pos.le, mul_inv, div_pow, Real.sq_sqrt hL.le, neg_div]
  ring

/-- The derivative of `½ erf(u/√v)` in the time `v` is the propagator of a line. -/
theorem hasDerivAt_halfErf_time (u : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v => halfErf v u) (lineKernel u v) v := by
  have h1 : HasDerivAt (fun v : ℝ => u/√v) (-(u / (2 * v * √v))) v := by
    refine ((hasDerivAt_const v u).div (Real.hasDerivAt_sqrt hv.ne')
      (Real.sqrt_pos.mpr hv).ne').congr_deriv ?_
    have h2 : √v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    rw [Real.sq_sqrt hv.le]
    field_simp
    ring
  refine (((hasDerivAt_gaussPrimitive _).comp v h1).const_mul (√Real.pi)⁻¹).congr_deriv ?_
  rw [lineKernel_eq_sqrt u hv]
  ring

/-- **The propagator of a line, integrated over its time** up to `L`. -/
theorem integral_lineKernel_jump (u : ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ v in Ioc 0 L, lineKernel u v = -jump L u := by
  have h1 := lineKernel_integrable u
  have h2 : Ioc 0 L ∪ Ioi L = Ioi 0 := Ioc_union_Ioi_eq_Ioi hL.le
  have h3 := setIntegral_union (μ := volume) (f := lineKernel u) (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (h1.mono_set (h2 ▸ subset_union_left)) (h1.mono_set (h2 ▸ subset_union_right))
  have h4 : Tendsto (fun v => halfErf v u) atTop (𝓝 0) := by
    have h5 := ((continuous_gaussPrimitive.tendsto 0).comp
      (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop :
        Tendsto (fun v : ℝ => u/√v) atTop (𝓝 0))).const_mul (√Real.pi)⁻¹
    rwa [intervalIntegral.integral_same, mul_zero] at h5
  rw [h2, integral_lineKernel, integral_Ioi_of_hasDerivAt_of_tendsto' (a := L)
    (fun v hv => hasDerivAt_halfErf_time u (hL.trans_le hv)) (h1.mono_set (Ioi_subset_Ioi hL.le))
      h4] at h3
  rw [jump]
  linarith

theorem jump_zero (L : ℝ) : jump L 0 = 0 := by simp [jump, halfErf]

/-- The jump is bounded by `1/2`. -/
theorem abs_jump_le (u : ℝ) {L : ℝ} (hL : 0 < L) : |jump L u| ≤ 1/2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [jump_zero, abs_zero]
    norm_num
  rw [← abs_neg, ← integral_lineKernel_jump u hL, ← integral_abs_lineKernel hu]
  exact abs_integral_le_integral_abs.trans (setIntegral_mono_set (lineKernel_integrable u).abs
    (.of_forall fun v => abs_nonneg _) (.of_forall fun v hv => hv.1))

theorem measurable_jump (L : ℝ) : Measurable (jump L) := by
  have h1 : (fun u : ℝ => ((SignType.sign u : SignType) : ℝ)) =
      fun u => if 0 < u then 1 else if u < 0 then -1 else 0 := by
    funext u
    rw [sign_apply]
    split_ifs <;> simp
  have h2 : Measurable fun u : ℝ => ((SignType.sign u : SignType) : ℝ) := h1 ▸
    .ite measurableSet_Ioi measurable_const (.ite measurableSet_Iio measurable_const
      measurable_const)
  exact (h2.div_const 2).sub (continuous_const.mul
    (continuous_gaussPrimitive.comp (continuous_id.div_const _))).measurable

/-- **Fubini for the time of a line** up to `L`: under an absolutely convergent integral minus the
propagator of a line, integrated over its time, gives the function `jump`. -/
theorem integral_mul_jump {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ] {A : Z → ℂ}
    (hA : Integrable A μ) {x : Z → ℝ} (hx : Measurable x) {L : ℝ} (hL : 0 < L) :
    ∫ v in Ioc 0 L, ∫ z, ((-lineKernel (x z) v : ℝ) : ℂ) * A z ∂μ =
      ∫ z, (jump L (x z) : ℂ) * A z ∂μ := by
  have h1 : Integrable (fun p : Z × ℝ => ((-lineKernel (x p.1) p.2 : ℝ) : ℂ) * A p.1)
      (μ.prod (volume.restrict (Ioc 0 L))) :=
    ((integrable_mul_lineKernel hA hx).mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))).neg.congr (.of_forall fun p => by
        simp [mul_comm])
  rw [← integral_integral_swap (f := fun z v => ((-lineKernel (x z) v : ℝ) : ℂ) * A z) h1]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [integral_mul_const, integral_complex_ofReal, integral_neg, integral_lineKernel_jump _ hL,
    neg_neg]

end HTProof
end
