module

public import HTProof.Analysis.Enveloped
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Integrals against kernels which are invariant under translations

Layer A, for statement U8(d) of `SPEC.md`. Let `K` be a kernel on `E` which is invariant under the
translations by a space `W`. The integral of `K F` does not change if `F` is replaced by the product
of a function `b` of the component in `W`, with the integral one, and the integral of `F` over the
translations by `W` (`TranslationTest.invariant`). One can choose `b` smooth with compact support
(`TranslationTest.cutoff`).
-/

@[expose] public section
noncomputable section
namespace HTProof.TranslationTest
open MeasureTheory MeasureTheory.Measure Filter Topology

variable {E W V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {ν : Measure E} [ν.IsAddHaarMeasure]
  (μ : Measure W) [μ.IsAddHaarMeasure]

/-- There is a smooth function with compact support on a larger space whose integral over the
subspace `W` is one. -/
theorem cutoff (ι : W →L[ℝ] V) (hi : Function.Injective ι) :
    ∃ b : V → ℂ, Enveloped 1 b ∧ HasCompactSupport b ∧
      Integrable (b ∘ ι) μ ∧ (∫ w, b (ι w) ∂μ) = 1 := by
  let u : ContDiffBump (0 : V) := ⟨1,2,by norm_num,by norm_num⟩
  let A := ∫ w, u (ι w) ∂μ
  have hq : HasCompactSupport (u ∘ ι) :=
    u.hasCompactSupport.comp_isClosedEmbedding (LinearMap.isClosedEmbedding_of_injective
      (f := ι.toLinearMap) (LinearMap.ker_eq_bot.mpr hi))
  have ha : 0 < A := (u.continuous.comp ι.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
    hq (fun _ => u.nonneg) (x := 0) (by
      rw [map_zero,u.one_of_mem_closedBall (Metric.mem_closedBall_self u.rIn_pos.le)]
      exact one_ne_zero)
  let b := fun x => (A : ℂ)⁻¹ * (u x : ℂ)
  have hc : HasCompactSupport b := by
    refine HasCompactSupport.of_support_subset_isCompact u.hasCompactSupport ?_
    exact fun x hx => subset_tsupport _ (fun h => hx (by simp [b,h]))
  have hd : ContDiff ℝ (⊤ : ℕ∞) b :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp u.contDiff)
  refine ⟨b,⟨hd,fun k => ?_⟩,hc,hd.continuous.comp ι.continuous |>.integrable_of_hasCompactSupport
    (hc.comp_isClosedEmbedding (LinearMap.isClosedEmbedding_of_injective
      (f := ι.toLinearMap) (LinearMap.ker_eq_bot.mpr hi))),?_⟩
  · simpa using (hc.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
      (hd.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  · simp only [b,integral_const_mul,integral_complex_ofReal]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')

/-- The integral of `F` is the integral of its average over the translations by `W`, times a
function `b` of the component in `W` with the integral one. -/
theorem average (ρ : W →L[ℝ] E) (P : E →L[ℝ] W) (hp : ∀ w, P (ρ w) = w)
    {b : W → ℂ} (hb : Integrable b μ) (hm : (∫ w, b w ∂μ) = 1)
    {F : E → ℂ} (hf : Integrable F ν) :
    (∫ x, F x ∂ν) = ∫ x, b (P x) * (∫ w, F (x + ρ w) ∂μ) ∂ν := by
  let H := fun x w => b (P x - w) * F x
  have h₁ : Integrable (Function.uncurry H) (ν.prod μ) := by
    have hmp : MeasurePreserving (fun z : E × W => (z.1,P z.1 - z.2)) (ν.prod μ) (ν.prod μ) :=
      (MeasurePreserving.id ν).skew_product (g := fun x w => P x - w)
        ((P.continuous.comp continuous_fst).sub continuous_snd).measurable
        (.of_forall fun x => (measurePreserving_sub_left μ (P x)).map_eq)
    have h := hmp.integrable_comp_of_integrable (hf.mul_prod hb)
    change Integrable (fun z : E × W => b (P z.1 - z.2) * F z.1) (ν.prod μ)
    simpa only [Function.comp_def,mul_comm] using h
  let J := fun w x => b (P x) * F (x + ρ w)
  have h₂ : Integrable (Function.uncurry J) (μ.prod ν) := by
    have hmp : MeasurePreserving (fun z : W × E => (z.1,z.2 + ρ z.1)) (μ.prod ν) (μ.prod ν) :=
      (MeasurePreserving.id μ).skew_product (g := fun w x => x + ρ w)
        (continuous_snd.add (ρ.continuous.comp continuous_fst)).measurable
        (.of_forall fun w => (measurePreserving_add_right ν (ρ w)).map_eq)
    have h := hmp.integrable_comp_of_integrable (measurePreserving_swap.integrable_comp_of_integrable h₁)
    change Integrable (fun z : W × E => b (P z.2) * F (z.2 + ρ z.1)) (μ.prod ν)
    simpa only [Function.comp_def,Prod.swap_prod_mk,Function.uncurry,H,J,map_add,hp,
      add_sub_cancel_right] using h
  calc
    _ = ∫ x, ∫ w, H x w ∂μ ∂ν := by
      simp only [H,integral_mul_const,integral_sub_left_eq_self,hm,one_mul]
    _ = ∫ w, ∫ x, H x w ∂ν ∂μ := integral_integral_swap h₁
    _ = ∫ w, ∫ x, J w x ∂ν ∂μ := by
      apply integral_congr_ae
      refine .of_forall fun w => ?_
      dsimp only
      rw [← integral_add_right_eq_self (fun x => H x w) (ρ w)]
      simp only [H,J,map_add,hp,add_sub_cancel_right]
    _ = _ := by rw [integral_integral_swap h₂]; simp only [J,integral_const_mul]

/-- **The same against a kernel which is invariant under the translations by `W`.** -/
theorem invariant (ρ : W →L[ℝ] E) (P : E →L[ℝ] W) (hp : ∀ w, P (ρ w) = w)
    {b : W → ℂ} (hb : Integrable b μ) (hm : (∫ w, b w ∂μ) = 1)
    {K F : E → ℂ} (hi : ∀ x w, K (x + ρ w) = K x)
    (hf : Integrable (fun x => K x * F x) ν) :
    (∫ x, K x * F x ∂ν) = ∫ x, K x * (b (P x) * (∫ w, F (x + ρ w) ∂μ)) ∂ν := by
  rw [average μ ρ P hp hb hm hf]
  simp only [hi,integral_const_mul,mul_left_comm]

end HTProof.TranslationTest
end
