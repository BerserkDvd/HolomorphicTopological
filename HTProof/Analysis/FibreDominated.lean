module

public import HTProof.Analysis.FormCalculus
public import HTProof.Analysis.InvariantSets
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Functions which are dominated along the fibre

Layer A: no graph and no field appears here.

Let `c` be a function on a product `X × M`, and let `μ` be a measure on the fibre `X`. The function
is *dominated* near a point `t₀` of `M` if `c` and its derivative are bounded, at all points above a
ball around `t₀`, by one integrable function of the point of `X` (`FibreDominated`).

* The integral along the fibre may be differentiated under the integral
  (`FibreDominated.fderiv_integral_apply`). It is continuously differentiable if `c` is
  (`FibreDominated.contDiffOn_integral`).
* **The integral of a derivative along the fibre vanishes**, over the whole fibre
  (`FibreDominated.integral_fderiv_fibre`) and over every set which is invariant under the
  translations in the direction of the derivative (`FibreDominated.integral_fderiv_invariant`).

The first statement holds for all measures, for example for the volume on a part of the fibre
(`FibreDominated.restrict`).
-/

@[expose] public section

namespace HTProof

open MeasureTheory Filter Topology

variable {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The function `c` on `X × M` is differentiable at the points above a ball around `t₀`, and
there `c` and its derivative are bounded by an integrable function of the point of `X`. -/
def FibreDominated (μ : Measure X) (c : X × M → ℂ) (t₀ : M) : Prop :=
  ∃ (r : ℝ) (g : X → ℝ), 0 < r ∧ Integrable g μ ∧ ∀ x, ∀ t ∈ Metric.ball t₀ r,
    DifferentiableAt ℝ c (x, t) ∧ ‖c (x, t)‖ ≤ g x ∧ ‖fderiv ℝ c (x, t)‖ ≤ g x

namespace FibreDominated

variable {μ : Measure X} {c c' : X × M → ℂ} {t₀ : M}

/-- The function zero is dominated. -/
theorem zero : FibreDominated μ (fun _ : X × M => (0 : ℂ)) t₀ :=
  ⟨1, fun _ => 0, one_pos, integrable_zero _ _ _, fun x t _ =>
    ⟨differentiableAt_const _, by simp, by simp⟩⟩

/-- The sum of two dominated functions is dominated. -/
theorem add (h : FibreDominated μ c t₀) (h' : FibreDominated μ c' t₀) :
    FibreDominated μ (fun p => c p + c' p) t₀ := by
  obtain ⟨r, g, hr, hg, h⟩ := h
  obtain ⟨r', g', hr', hg', h'⟩ := h'
  refine ⟨min r r', fun x => g x + g' x, lt_min hr hr', hg.add hg', fun x t ht => ?_⟩
  obtain ⟨hd, hb, hb'⟩ := h x t (Metric.ball_subset_ball (min_le_left _ _) ht)
  obtain ⟨hd', hc, hc'⟩ := h' x t (Metric.ball_subset_ball (min_le_right _ _) ht)
  refine ⟨hd.fun_add hd', (norm_add_le _ _).trans (add_le_add hb hc), ?_⟩
  rw [fderiv_fun_add hd hd']
  exact (norm_add_le _ _).trans (add_le_add hb' hc')

/-- A multiple of a dominated function is dominated. -/
theorem const_mul (h : FibreDominated μ c t₀) (a : ℂ) :
    FibreDominated μ (fun p => a * c p) t₀ := by
  obtain ⟨r, g, hr, hg, h⟩ := h
  refine ⟨r, fun x => ‖a‖ * g x, hr, hg.const_mul _, fun x t ht => ?_⟩
  obtain ⟨hd, hb, hb'⟩ := h x t ht
  refine ⟨hd.const_mul a, ?_, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · rw [fderiv_const_mul hd, norm_smul]
    exact mul_le_mul_of_nonneg_left hb' (norm_nonneg _)

/-- A finite sum of dominated functions is dominated. -/
theorem sum {κ : Type*} (s : Finset κ) (f : κ → X × M → ℂ)
    (h : ∀ k ∈ s, FibreDominated μ (f k) t₀) :
    FibreDominated μ (fun p => ∑ k ∈ s, f k p) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : FibreDominated μ (fun _ : X × M => (0 : ℂ)) t₀)
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

/-- A constant linear functional of a form whose coefficients are dominated is dominated. -/
theorem linear {J : Type*} [LinearOrder J] [Fintype J] {ω : Form (X × M) J}
    (h : ∀ K, FibreDominated μ (Form.coeff K ω) t₀) (l : Grassmann J →ₗ[ℂ] ℂ) :
    FibreDominated μ (fun p => l (ω p)) t₀ := by
  have hfun : (fun p => l (ω p))
      = fun p => ∑ K, l (Grassmann.monomial K) * Form.coeff K ω p := by
    funext p
    conv_lhs => rw [Form.eq_sum_coeff ω p]
    simp [map_sum, mul_comm]
  rw [hfun]
  exact sum _ _ fun K _ => (h K).const_mul _

/-- A function which is dominated along the fibre is dominated along every part of the fibre. -/
theorem restrict (h : FibreDominated μ c t₀) (S : Set X) :
    FibreDominated (μ.restrict S) c t₀ := by
  obtain ⟨r, g, hr, hg, h⟩ := h
  exact ⟨r, g, hr, hg.restrict, h⟩

/-- The derivative along the fibre. -/
theorem hasFDerivAt_fibre (h : FibreDominated μ c t₀) (x : X) :
    HasFDerivAt (fun x' : X => c (x', t₀))
      ((fderiv ℝ c (x, t₀)).comp (ContinuousLinearMap.inl ℝ X M)) x := by
  obtain ⟨r, g, hr, -, h⟩ := h
  exact ((h x t₀ (Metric.mem_ball_self hr)).1.hasFDerivAt).comp x (hasFDerivAt_prodMk_left x t₀)

omit [MeasurableSpace X] in
/-- The norm of the restriction of a linear map to the directions of the base. -/
theorem norm_comp_inr_le (A : X × M →L[ℝ] ℂ) :
    ‖A.comp (ContinuousLinearMap.inr ℝ X M)‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => by
    refine (A.le_opNorm _).trans (le_of_eq ?_)
    simp

variable [BorelSpace X]

/-- The function is integrable along the fibre over `t₀`. -/
theorem integrable (h : FibreDominated μ c t₀) : Integrable (fun x => c (x, t₀)) μ := by
  have hcont : Continuous fun x : X => c (x, t₀) :=
    continuous_iff_continuousAt.2 fun x => (h.hasFDerivAt_fibre x).continuousAt
  obtain ⟨r, g, hr, hg, h⟩ := h
  exact hg.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (h x t₀ (Metric.mem_ball_self hr)).2.1)

variable [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ M]

/-- The derivative in a fixed direction is integrable along the fibre. -/
theorem integrable_fderiv_apply (h : FibreDominated μ c t₀) (w : X × M) :
    Integrable (fun x => fderiv ℝ c (x, t₀) w) μ := by
  obtain ⟨r, g, hr, hg, h⟩ := h
  have hmeas : Measurable fun x : X => fderiv ℝ c (x, t₀) w :=
    (measurable_fderiv_apply_const ℝ c w).comp (measurable_id.prodMk measurable_const)
  refine (hg.mul_const ‖w‖).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨-, -, hb⟩ := h x t₀ (Metric.mem_ball_self hr)
  exact ((fderiv ℝ c (x, t₀)).le_opNorm w).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- The derivative along the base is a measurable function of the point of the fibre. -/
theorem aestronglyMeasurable_fderiv_comp_inr (c : X × M → ℂ) (t₀ : M) :
    AEStronglyMeasurable
      (fun x : X => (fderiv ℝ c (x, t₀)).comp (ContinuousLinearMap.inr ℝ X M)) μ := by
  have h1 : Measurable fun x : X => fderiv ℝ c (x, t₀) :=
    (measurable_fderiv ℝ c).comp (measurable_id.prodMk measurable_const)
  have h2 : Continuous fun A : X × M →L[ℝ] ℂ => A.comp (ContinuousLinearMap.inr ℝ X M) :=
    ((ContinuousLinearMap.compL ℝ M (X × M) ℂ).flip (ContinuousLinearMap.inr ℝ X M)).continuous
  exact (h2.measurable.comp h1).aestronglyMeasurable

/-! ### Derivatives along the base -/

/-- Differentiation under the integral along the base. -/
theorem hasFDerivAt_integral (h : FibreDominated μ c t₀) :
    HasFDerivAt (fun t => ∫ x, c (x, t) ∂μ)
      (∫ x, (fderiv ℝ c (x, t₀)).comp (ContinuousLinearMap.inr ℝ X M) ∂μ) t₀ := by
  have hint := h.integrable
  obtain ⟨r, g, hr, hg, h⟩ := h
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun t x => c (x, t))
    (F' := fun t x => (fderiv ℝ c (x, t)).comp (ContinuousLinearMap.inr ℝ X M))
    (bound := g) (Metric.ball_mem_nhds t₀ hr) ?_ hint
    (aestronglyMeasurable_fderiv_comp_inr c t₀) ?_ hg ?_
  · filter_upwards [Metric.ball_mem_nhds t₀ hr] with t ht
    have hcont : Continuous fun x : X => c (x, t) :=
      continuous_iff_continuousAt.2 fun x =>
        ((h x t ht).1.continuousAt).comp (f := fun x' : X => (x', t))
          (continuous_id.prodMk continuous_const).continuousAt
    exact hcont.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x t ht => (norm_comp_inr_le _).trans (h x t ht).2.2
  · exact Filter.Eventually.of_forall fun x t ht =>
      ((h x t ht).1.hasFDerivAt).comp t (hasFDerivAt_prodMk_right x t)

/-- Differentiation under the integral along the base, in a fixed direction. -/
theorem fderiv_integral_apply (h : FibreDominated μ c t₀) (u : M) :
    fderiv ℝ (fun t => ∫ x, c (x, t) ∂μ) t₀ u = ∫ x, fderiv ℝ c (x, t₀) (0, u) ∂μ := by
  have hF' : Integrable
      (fun x : X => (fderiv ℝ c (x, t₀)).comp (ContinuousLinearMap.inr ℝ X M)) μ := by
    obtain ⟨r, g, hr, hg, h'⟩ := h
    exact hg.mono' (aestronglyMeasurable_fderiv_comp_inr c t₀)
      (Filter.Eventually.of_forall fun x =>
        (norm_comp_inr_le _).trans (h' x t₀ (Metric.mem_ball_self hr)).2.2)
  rw [h.hasFDerivAt_integral.fderiv, ContinuousLinearMap.integral_apply hF' u]
  rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The integral along the fibre is continuously differentiable** on an open set `U` of the base,
if the function is, and if it is dominated near every point of `U`. -/
theorem contDiffOn_integral {U : Set M} (hU : IsOpen U) (hd : ∀ t ∈ U, FibreDominated μ c t)
    (hc : ∀ x, ∀ t ∈ U, ContDiffAt ℝ 1 c (x, t)) :
    ContDiffOn ℝ 1 (fun t => ∫ x, c (x, t) ∂μ) U := by
  borelize M
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun t ht =>
    (hd t ht).hasFDerivAt_integral.differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  have he : fderiv ℝ (fun t => ∫ x, c (x, t) ∂μ) =ᶠ[𝓝 t]
      fun t => ∫ x, (fderiv ℝ c (x, t)).comp (ContinuousLinearMap.inr ℝ X M) ∂μ := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact (hd s hs).hasFDerivAt_integral.fderiv
  refine ContinuousAt.congr ?_ he.symm
  obtain ⟨r, g, hr, hg, h⟩ := hd t ht
  refine continuousAt_of_dominated (bound := g)
    (.of_forall fun s => aestronglyMeasurable_fderiv_comp_inr c s) ?_
      hg (.of_forall fun x => ?_)
  · filter_upwards [Metric.ball_mem_nhds t hr] with s hs
    exact .of_forall fun x => (norm_comp_inr_le _).trans (h x s hs).2.2
  · have h1 : ContinuousAt (fderiv ℝ c) (x, t) :=
      ((hc x t ht).fderiv_right (m := 0) (by simp)).continuousAt
    exact (h1.comp (f := fun s => (x, s))
      (continuous_const.prodMk continuous_id).continuousAt).clm_comp continuousAt_const

variable {J JM : Type*}

/-- The derivative along a direction of a frame is integrable along the fibre. -/
theorem integrable_frameDeriv (h : FibreDominated μ c t₀) (F : Frame (X × M) J) (j : J) :
    Integrable (fun x => F.deriv j c (x, t₀)) μ :=
  (h.integrable_fderiv_apply _).add ((h.integrable_fderiv_apply _).const_mul Complex.I)

/-- The derivative of the integral along a direction of the base is the integral of the
derivative. -/
theorem frameDeriv_integral (h : FibreDominated μ c t₀) (F : Frame (X × M) J)
    (FM : Frame M JM) (j : J) (e : JM) (hre : F.re j = (0, FM.re e))
    (him : F.im j = (0, FM.im e)) :
    FM.deriv e (fun t => ∫ x, c (x, t) ∂μ) t₀ = ∫ x, F.deriv j c (x, t₀) ∂μ := by
  simp only [Frame.deriv]
  rw [h.fderiv_integral_apply, h.fderiv_integral_apply,
    integral_add (h.integrable_fderiv_apply _)
      ((h.integrable_fderiv_apply _).const_mul Complex.I), integral_const_mul, hre, him]

/-! ### Derivatives along the fibre -/

variable [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure]

/-- **The integral of a derivative over an invariant set.** If a set is invariant under the
translations along `v`, the integral over this set of the derivative along `v` is zero. -/
theorem integral_fderiv_invariant (h : FibreDominated μ c t₀) {S : Set X} (hS : MeasurableSet S)
    {v : X} (hv : ∀ x ∈ S, ∀ r : ℝ, x + r • v ∈ S) :
    ∫ x in S, fderiv ℝ c (x, t₀) (v, 0) ∂μ = 0 := by
  have hd (x : X) : fderiv ℝ (fun x' : X => c (x', t₀)) x v = fderiv ℝ c (x, t₀) (v, 0) := by
    rw [(h.hasFDerivAt_fibre x).fderiv]
    rfl
  simp only [← hd]
  exact setIntegral_fderiv_eq_zero hS hv (fun x => (h.hasFDerivAt_fibre x).differentiableAt)
    h.integrable (by simpa only [hd] using h.integrable_fderiv_apply (v, 0))

/-- The integral of a derivative along the fibre vanishes. -/
theorem integral_fderiv_fibre (h : FibreDominated μ c t₀) (v : X) :
    ∫ x, fderiv ℝ c (x, t₀) (v, 0) ∂μ = 0 := by
  simpa using h.integral_fderiv_invariant .univ (v := v) fun _ _ _ => Set.mem_univ _

/-- The same for the derivative along a direction of a frame, if the set is invariant under the
translations along the two vectors of this direction. -/
theorem integral_frameDeriv_invariant (h : FibreDominated μ c t₀) {S : Set X}
    (hS : MeasurableSet S) (F : Frame (X × M) J) {j : J} {v w : X} (hre : F.re j = (v, 0))
    (him : F.im j = (w, 0)) (hv : ∀ x ∈ S, ∀ r : ℝ, x + r • v ∈ S)
    (hw : ∀ x ∈ S, ∀ r : ℝ, x + r • w ∈ S) : ∫ x in S, F.deriv j c (x, t₀) ∂μ = 0 := by
  simp only [Frame.deriv, hre, him]
  rw [integral_add (h.integrable_fderiv_apply _).integrableOn
    ((h.integrable_fderiv_apply _).const_mul Complex.I).integrableOn, integral_const_mul,
    h.integral_fderiv_invariant hS hv, h.integral_fderiv_invariant hS hw, mul_zero, add_zero]

/-- The integral of the derivative along a direction of the fibre vanishes. -/
theorem integral_frameDeriv_fibre (h : FibreDominated μ c t₀) (F : Frame (X × M) J) (j : J)
    (hre : (F.re j).2 = 0) (him : (F.im j).2 = 0) : ∫ x, F.deriv j c (x, t₀) ∂μ = 0 := by
  simpa using h.integral_frameDeriv_invariant .univ F (v := (F.re j).1) (w := (F.im j).1)
    (Prod.ext rfl hre) (Prod.ext rfl him) (fun _ _ _ => Set.mem_univ _) fun _ _ _ => Set.mem_univ _

end FibreDominated

end HTProof
