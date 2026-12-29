module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrals of powers over the half-line

Layer A of `SPEC.md`: no graph and no field appears here.

* `integral_affine_rpow`: `∫_0^∞ (s v + E)^(-(a+1)) dv = E^(-a) / (a s)` for `a > 0`.
* `integral_beta_half`: `∫_0^∞ (b v)^(-1/2) (b + v)^(-2) dv = π / (2 b²)`.
* `integral_rpow_mul_exp_div`: `∫_0^∞ τ^(-a-1) exp(-A/τ) dτ = Γ(a) A^(-a)` for `a, A > 0`, and
  `rpow_mul_Gamma_half`: `π^(-1/2) Γ(1/2) = 1`.
* `integral_combination`: linear combinations of two real functions with complex coefficients.
-/

@[expose] public section

namespace HTProof

open MeasureTheory Set Filter Topology

/-- `∫_0^∞ (s v + E)^(-(a+1)) dv = E^(-a) / (a s)` for `a > 0`, and the integral converges
absolutely. -/
theorem integral_affine_rpow {s E a : ℝ} (hs : 0 < s) (hE : 0 < E) (ha : 0 < a) :
    IntegrableOn (fun v => (s * v + E) ^ (-(a + 1))) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), (s * v + E) ^ (-(a + 1)) = E ^ (-a) / (a * s) := by
  have hp (v : ℝ) (hv : v ∈ Ici (0 : ℝ)) : 0 < s * v + E :=
    add_pos_of_nonneg_of_pos (mul_nonneg hs.le hv) hE
  have hd (v : ℝ) (hv : v ∈ Ici (0 : ℝ)) : HasDerivAt
      (fun v => -(s * v + E) ^ (-a) / (a * s)) ((s * v + E) ^ (-(a + 1))) v := by
    have h1 : HasDerivAt (fun v => s * v + E) s v := by
      simpa using ((hasDerivAt_id v).const_mul s).add_const E
    refine ((h1.rpow_const (p := -a) (.inl (hp v hv).ne')).neg.div_const (a * s)).congr_deriv ?_
    rw [show -a - 1 = -(a + 1) by ring]
    field_simp
  have hn (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) : 0 ≤ (s * v + E) ^ (-(a + 1)) :=
    Real.rpow_nonneg (hp v (Ioi_subset_Ici_self hv)).le _
  have hl : Tendsto (fun v : ℝ => -(s * v + E) ^ (-a) / (a * s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ => s * v + E) atTop atTop :=
      tendsto_atTop_add_const_right _ E (tendsto_id.const_mul_atTop hs)
    simpa using (((tendsto_rpow_neg_atTop ha).comp h1).neg.div_const (a * s))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl, mul_zero, zero_add]
  ring

/-- `∫_0^∞ (b v)^(-1/2) (b + v)^(-2) dv = π / (2 b²)`. With `w = √(v / b)` a primitive is
`(arctan w + w / (1 + w²)) / b²`. -/
theorem integral_beta_half {b : ℝ} (hb : 0 < b) :
    ∫ v in Ioi (0 : ℝ), (b * v) ^ (-(1 / 2 : ℝ)) / (b + v) ^ 2 = Real.pi / 2 / b ^ 2 := by
  let w (v : ℝ) : ℝ := √(v / b)
  let g (v : ℝ) : ℝ := (Real.arctan (w v) + w v / (1 + w v ^ 2)) / b ^ 2
  have hw : Continuous w := (continuous_id.div_const b).sqrt
  have hp (v : ℝ) : 1 + w v ^ 2 ≠ 0 := by positivity
  have hg : Continuous g := ((Real.continuous_arctan.comp hw).add
    (hw.div₀ (continuous_const.add (hw.pow 2)) hp)).div_const _
  have hd (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) :
      HasDerivAt g ((b * v) ^ (-(1 / 2 : ℝ)) / (b + v) ^ 2) v := by
    have hv : 0 < v := hv
    have h0 : 0 < v / b := div_pos hv hb
    have h1 : 0 < w v := Real.sqrt_pos.mpr h0
    have h2 : w v ^ 2 = v / b := Real.sq_sqrt h0.le
    have h3 : HasDerivAt w (1 / b / (2 * w v)) v := ((hasDerivAt_id v).div_const b).sqrt h0.ne'
    have h4 : (b * v) ^ (-(1 / 2 : ℝ)) = (b * w v)⁻¹ := by
      rw [Real.rpow_neg (mul_pos hb hv).le, ← Real.sqrt_eq_rpow, show b * v = b ^ 2 * (v / b) by
        field_simp, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
    refine ((h3.arctan.add (h3.div ((h3.pow 2).const_add 1) (hp v))).div_const
      (b ^ 2)).congr_deriv ?_
    have h5 : v = b * w v ^ 2 := by rw [h2]; field_simp
    rw [h4]
    simp only [Pi.pow_apply]
    generalize w v = u at *
    subst h5
    field_simp
    ring
  have hn (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) : 0 ≤ (b * v) ^ (-(1 / 2 : ℝ)) / (b + v) ^ 2 := by
    have hv : 0 < v := hv
    positivity
  have hl : Tendsto g atTop (𝓝 (Real.pi / 2 / b ^ 2)) := by
    have h1 : Tendsto w atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const hb)
    have h2 : Tendsto (fun v => Real.arctan (w v)) atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp h1
    have h3 : Tendsto (fun v => w v / (1 + w v ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero (fun v => by positivity) (fun v => ?_) h1.inv_tendsto_atTop
      have h0 : 0 ≤ w v := Real.sqrt_nonneg _
      rcases h0.eq_or_lt with h | h
      · simp [← h]
      · rw [Pi.inv_apply, div_le_iff₀ (by positivity)]
        field_simp
        nlinarith
    simpa using (h2.add h3).div_const (b ^ 2)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hg.continuousWithinAt hd hn hl]
  simp [g, w]

/-- `∫_0^∞ τ^(-a-1) exp(-A/τ) dτ = Γ(a) A^(-a)` for positive `a` and `A`, and the integral converges
absolutely. -/
theorem integral_rpow_mul_exp_div {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    IntegrableOn (fun τ => τ ^ (-a - 1) * Real.exp (-A / τ)) (Ioi 0) ∧
      ∫ τ in Ioi (0 : ℝ), τ ^ (-a - 1) * Real.exp (-A / τ) = Real.Gamma a * A ^ (-a) := by
  -- substitute `1 / τ`
  have h1 (τ : ℝ) (hτ : 0 < τ) : (|(-1 : ℝ)| * τ ^ ((-1 : ℝ) - 1)) •
      ((τ ^ (-1 : ℝ)) ^ (a - 1) * Real.exp (-(A * τ ^ (-1 : ℝ)))) =
        τ ^ (-a - 1) * Real.exp (-A / τ) := by
    rw [smul_eq_mul, abs_neg, abs_one, one_mul, ← mul_assoc, ← Real.rpow_mul hτ.le,
      ← Real.rpow_add hτ, Real.rpow_neg_one, ← neg_mul, ← div_eq_mul_inv]
    congr 2
    ring
  have h2 : ∫ τ in Ioi (0 : ℝ), τ ^ (-a - 1) * Real.exp (-A / τ) =
      Real.Gamma a * A ^ (-a) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi h1,
      integral_comp_rpow_Ioi (fun x => x ^ (a - 1) * Real.exp (-(A * x))) (by norm_num),
      Real.integral_rpow_mul_exp_neg_mul_Ioi ha hA, one_div, Real.inv_rpow hA.le,
      Real.rpow_neg hA.le, mul_comm]
  exact ⟨not_imp_comm.mp integral_undef (h2 ▸
    (mul_pos (Real.Gamma_pos_of_pos ha) (Real.rpow_pos_of_pos hA _)).ne'), h2⟩

/-- `π^(-1/2) Γ(1/2) = 1`. -/
theorem rpow_mul_Gamma_half : Real.pi ^ (-(1 : ℝ) / 2) * Real.Gamma (1 / 2) = 1 := by
  rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
  norm_num

/-- The integral over the half-line of a combination of two real functions with complex
coefficients. -/
theorem integral_combination {r₁ r₂ : ℝ → ℝ} (h₁ : IntegrableOn r₁ (Ioi 0))
    (h₂ : IntegrableOn r₂ (Ioi 0)) (c₁ c₂ : ℂ) :
    ∫ v in Ioi (0 : ℝ), (c₁ * (r₁ v : ℂ) + c₂ * (r₂ v : ℂ)) =
      c₁ * ((∫ v in Ioi (0 : ℝ), r₁ v : ℝ) : ℂ) + c₂ * ((∫ v in Ioi (0 : ℝ), r₂ v : ℝ) : ℂ) := by
  have h₃ : IntegrableOn (fun v => c₁ * (r₁ v : ℂ)) (Ioi 0) := h₁.ofReal.const_mul c₁
  have h₄ : IntegrableOn (fun v => c₂ * (r₂ v : ℂ)) (Ioi 0) := h₂.ofReal.const_mul c₂
  rw [integral_add h₃ h₄, integral_const_mul, integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal]

end HTProof
