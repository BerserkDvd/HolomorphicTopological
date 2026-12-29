module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Integrals of `t^r e^(-a/t)` over the heat time

Layer A, for statement D8 of `SPEC.md`, section 7. For `a > 0` and any real exponent `r` the
function `t^r e^(-a/t)` (`density`) is integrable over the times in `(0, L]` (`integrable`). Here
`a` stands for the square of a distance. The integral (`integrated`) is a smooth function of `a > 0`
(`integrated_smooth`), and its derivative is minus the integral for the exponent `r - 1`
(`integrated_deriv`).
-/

@[expose] public section
noncomputable section

namespace HTProof.RadialHeat

open Filter Topology MeasureTheory Set

/-- The function `t^r e^(-a/t)` of the time `t > 0`, continued by zero to `t ≤ 0`. -/
def density (r a t : ℝ) : ℝ :=
  if 0 < t then t ^ r * Real.exp (-a / t) else 0

/-- The value of `density` at a positive time. -/
theorem density_pos {r a t : ℝ} (ht : 0 < t) :
    density r a t = t ^ r * Real.exp (-a / t) := if_pos ht

/-- At the time zero the function `density` is zero. -/
theorem density_zero (r a : ℝ) : density r a 0 = 0 := by simp [density]

/-- For `a > 0` the function `t^r e^(-a/t)` tends to zero for `t → 0`, for every exponent `r`. -/
theorem tendsto_zero (r : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (density r a) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-r) a ha).comp
    tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Function.comp_apply,density_pos ht',← Real.rpow_neg_eq_inv_rpow,neg_neg,div_eq_mul_inv]

/-- For `a > 0` the function `density r a` of the time is continuous. -/
theorem continuous (r : ℝ) {a : ℝ} (ha : 0 < a) : Continuous (density r a) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  rcases lt_trichotomy t 0 with hn | rfl | hp
  · have hc : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t := continuousAt_const
    refine hc.congr ?_
    filter_upwards [gt_mem_nhds hn] with u hu
    exact (if_neg (not_lt.mpr hu.le)).symm
  · rw [ContinuousAt, ← nhdsLE_sup_nhdsGE (0 : ℝ), tendsto_sup]
    constructor
    · have h : density r a =ᶠ[𝓝[≤] 0] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact if_neg (not_lt.mpr hu)
      rw [density_zero]
      exact tendsto_const_nhds.congr' h.symm
    · change ContinuousWithinAt (density r a) (Ici 0) 0
      rw [← continuousWithinAt_Ioi_iff_Ici]
      simpa [ContinuousWithinAt,density_zero] using tendsto_zero r ha
  · have he : ContinuousAt (fun u : ℝ => -a / u) t := by
      exact continuousAt_const.div continuousAt_id hp.ne'
    have hh : ContinuousAt (fun u : ℝ => u ^ r * Real.exp (-a / u)) t :=
      (Real.continuousAt_rpow_const t r (.inl hp.ne')).mul he.rexp
    refine hh.congr ?_
    filter_upwards [lt_mem_nhds hp] with u hu
    exact (density_pos hu).symm

/-- For `a > 0` the function `t^r e^(-a/t)` is integrable over `(0, L]`. -/
theorem integrable (r : ℝ) {a : ℝ} (ha : 0 < a) (L : ℝ) :
    IntegrableOn (density r a) (Ioc 0 L) :=
  ((continuous r ha).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- The integral `∫_0^L t^r e^(-a/t) dt` as a function of `a`. -/
def integrated (r L a : ℝ) : ℝ :=
  ∫ t in Ioc 0 L, density r a t

/-- The derivative of `t^r e^(-a/t)` in `a` is `-t^(r-1) e^(-a/t)`. -/
theorem density_deriv (r a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => density r u t) (-density (r-1) a t) a := by
  simp only [density_pos ht]
  have h := (((hasDerivAt_id a).neg.div_const t).exp.const_mul (t^r))
  convert h using 1
  · rfl
  · rw [Real.rpow_sub ht, Real.rpow_one]
    simp only [Pi.neg_apply,id_eq]
    ring

/-- The function `t^r e^(-a/t)` is nonnegative and decreasing in `a`. -/
theorem abs_density_le (r : ℝ) {a b t : ℝ} (ht : 0 < t) (hab : a ≤ b) :
    ‖density r b t‖ ≤ density r a t := by
  simp only [density_pos ht, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    exact div_le_div_of_nonneg_right (neg_le_neg hab) ht.le)) (Real.rpow_nonneg ht.le _)

/-- **The derivative of the integral** in `a > 0` is minus the integral for the exponent `r - 1`. -/
theorem integrated_deriv (r L : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (integrated r L) (-integrated (r-1) L a) a := by
  let μ := volume.restrict (Ioc 0 L)
  have hs : Ioi (a/2) ∈ 𝓝 a := Ioi_mem_nhds (by linarith)
  have hμ : ∀ᵐ t ∂μ, t ∈ Ioc 0 L := ae_restrict_mem measurableSet_Ioc
  have hF : ∀ᶠ b in 𝓝 a, AEStronglyMeasurable (density r b) μ := by
    filter_upwards [hs] with b hb
    exact (integrable r (by linarith [show a/2 < b from hb]) L).aestronglyMeasurable
  have hB : Integrable (density (r-1) (a/2)) μ := integrable _ (by linarith) _
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun b t => density r b t)
    (F' := fun b t => -density (r-1) b t)
    (bound := density (r-1) (a/2)) hs hF
    (integrable r ha L) ((integrable (r-1) ha L).neg.aestronglyMeasurable)
    (hμ.mono fun t ht b hb => by
      rw [norm_neg]; exact abs_density_le _ ht.1 hb.le)
    hB (hμ.mono fun t ht b _ => density_deriv r b ht.1)
  simpa only [integrated,μ,integral_neg] using! hh.2

/-- **The integral is a smooth function of `a > 0`.** -/
theorem integrated_smooth (r L : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (integrated r L) (Ioi 0) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing r with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun a ha => (integrated_deriv r L ha).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun a ha => (integrated_deriv r L ha).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have hi : ContDiffOn ℝ (n : ℕ∞) (integrated (r-1) L) (Ioi 0) := ih (r-1)
    exact hi.neg.congr (fun a ha => (integrated_deriv r L ha).deriv)

end HTProof.RadialHeat
end
