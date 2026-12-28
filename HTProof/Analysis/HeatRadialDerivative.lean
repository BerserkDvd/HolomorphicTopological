module

public import HTProof.Analysis.RadialHeatIntegral
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiating radial heat integrals in a spatial variable

Layer A. The spatial dependence is allowed in both the smooth multiplier
and the radius. The derivative at a positive radius integrates
absolutely and can be taken under the time integral.
-/

@[expose] public section
noncomputable section

namespace HTProof.RadialHeat

open MeasureTheory Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E → ℝ} {g : E → ℂ} {x : E}

theorem spatial_density_derivative (r : ℝ) (ha : DifferentiableAt ℝ a x)
    (hg : DifferentiableAt ℝ g x) {t : ℝ} (ht : 0 < t) (v : E) :
    fderiv ℝ (fun y => g y * (density r (a y) t : ℂ)) x v =
      fderiv ℝ g x v * (density r (a x) t : ℂ) -
        (g x * (fderiv ℝ a x v : ℂ)) * (density (r-1) (a x) t : ℂ) := by
  have h := (density_deriv r (a x) ht).hasFDerivAt.comp x ha.hasFDerivAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x h
  have hprod := hg.hasFDerivAt.mul hc
  change fderiv ℝ (g * (Complex.ofRealCLM ∘ (fun u => density r u t) ∘ a)) x v = _
  rw [hprod.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    Complex.ofRealCLM_apply,Function.comp_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

theorem spatial_integrated_derivative (r L : ℝ) (ha : DifferentiableAt ℝ a x)
    (hg : DifferentiableAt ℝ g x) (hax : 0 < a x) (v : E) :
    fderiv ℝ (fun y => g y * (integrated r L (a y) : ℂ)) x v =
      fderiv ℝ g x v * (integrated r L (a x) : ℂ) -
        (g x * (fderiv ℝ a x v : ℂ)) * (integrated (r-1) L (a x) : ℂ) := by
  have h := (integrated_deriv r L hax).hasFDerivAt.comp x ha.hasFDerivAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x h
  change fderiv ℝ (g * (Complex.ofRealCLM ∘ integrated r L ∘ a)) x v = _
  rw [(hg.hasFDerivAt.mul hc).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    Complex.ofRealCLM_apply,Function.comp_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

theorem spatial_derivative_integrable (r L : ℝ) (ha : DifferentiableAt ℝ a x)
    (hg : DifferentiableAt ℝ g x) (hax : 0 < a x) (v : E) :
    IntegrableOn (fun t => fderiv ℝ (fun y => g y * (density r (a y) t : ℂ)) x v)
      (Ioc 0 L) := by
  have h₁ := (integrable r hax L).ofReal.const_mul (fderiv ℝ g x v)
  have h₂ := (integrable (r-1) hax L).ofReal.const_mul (g x * (fderiv ℝ a x v : ℂ))
  exact (h₁.sub h₂).congr ((ae_restrict_mem measurableSet_Ioc).mono
    fun t ht => (spatial_density_derivative r ha hg ht.1 v).symm)

theorem spatial_derivative_integral (r L : ℝ) (ha : DifferentiableAt ℝ a x)
    (hg : DifferentiableAt ℝ g x) (hax : 0 < a x) (v : E) :
    fderiv ℝ (fun y => g y * (integrated r L (a y) : ℂ)) x v =
      ∫ t in Ioc 0 L, fderiv ℝ (fun y => g y * (density r (a y) t : ℂ)) x v := by
  rw [spatial_integrated_derivative r L ha hg hax v]
  have he : ∀ t ∈ Ioc 0 L,
      fderiv ℝ (fun y => g y * (density r (a y) t : ℂ)) x v =
        fderiv ℝ g x v * (density r (a x) t : ℂ) -
          (g x * (fderiv ℝ a x v : ℂ)) * (density (r-1) (a x) t : ℂ) :=
    fun _ ht => spatial_density_derivative r ha hg ht.1 v
  rw [setIntegral_congr_fun measurableSet_Ioc he,
    integral_sub ((integrable r hax L).ofReal.const_mul _)
      ((integrable (r-1) hax L).ofReal.const_mul _),
    integral_const_mul,integral_const_mul,integral_complex_ofReal,integral_complex_ofReal,
    integrated,integrated]

/-- One-dimensional version of the lower heat-box limit, for any
integrable function. The endpoints are not assigned special values. -/
theorem tendsto_cutoff {f : ℝ → ℂ} {L : ℝ} (hf : IntegrableOn f (Ioc 0 L)) :
    Tendsto (fun ε : ℝ => ∫ t in Icc ε L, f t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioc 0 L, f t)) := by
  let μ := volume.restrict (Ioc 0 L)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := 𝓝[>] (0 : ℝ)) (F := fun ε t => (Icc ε L).indicator f t) (f := f)
    (fun t => ‖f t‖) (.of_forall fun ε => hf.aestronglyMeasurable.indicator measurableSet_Icc)
    (.of_forall fun ε => .of_forall fun t => by
      by_cases ht : t ∈ Icc ε L
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht,norm_zero]; exact norm_nonneg _)
    hf.norm ?_
  · refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hsub : Icc ε L ⊆ Ioc 0 L := fun t ht => ⟨lt_of_lt_of_le hε ht.1,ht.2⟩
    change (∫ t in Ioc 0 L, (Icc ε L).indicator f t) = _
    rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr hsub]
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < t :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ht.1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with ε hε
    have ht' : t ∈ Icc ε L := ⟨hε.le,ht.2⟩
    rw [indicator_of_mem ht']

end HTProof.RadialHeat
end
