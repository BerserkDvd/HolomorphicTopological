module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The integral of a derivative over a set which is invariant under translations

Layer A. Let `S` be a measurable set which is invariant under the translations along a vector `v`,
and let `f` be a function which is integrable together with its derivative along `v`. **Then the
integral over `S` of the derivative of `f` along `v` is zero** (`setIntegral_fderiv_eq_zero`). For
example, `S` can be the set of the points for which some of the other coordinates are positive.

The indicator function of `S` has the derivative zero along `v`, and the statement is integration by
parts on the whole space.
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The integral over an invariant set of a derivative** along the direction `v` of the
translations is zero. -/
theorem setIntegral_fderiv_eq_zero {S : Set E} (hS : MeasurableSet S) {v : E}
    (hv : ∀ x ∈ S, ∀ r : ℝ, x + r • v ∈ S) {f : E → ℂ} (hd : Differentiable ℝ f)
    (hf : Integrable f μ) (hf' : Integrable (fun x => fderiv ℝ f x v) μ) :
    ∫ x in S, fderiv ℝ f x v ∂μ = 0 := by
  have hv' (x : E) (r : ℝ) : x + r • v ∈ S ↔ x ∈ S :=
    ⟨fun hx => by simpa [add_assoc, ← add_smul] using hv _ hx (-r), fun hx => hv x hx r⟩
  have h1 (g : E → ℂ) (hg : Integrable g μ) : Integrable (fun x => S.indicator 1 x * g x) μ := by
    refine (hg.indicator hS).congr (.of_forall fun x => ?_)
    by_cases hx : x ∈ S <;> simp [hx]
  -- the indicator function is constant along `v`
  have h2 (x : E) : HasLineDerivAt ℝ (S.indicator (1 : E → ℂ)) 0 x v := by
    unfold HasLineDerivAt
    have h3 : (fun r : ℝ => S.indicator (1 : E → ℂ) (x + r • v)) =
        fun _ => S.indicator (1 : E → ℂ) x := by
      funext r
      by_cases hx : x ∈ S <;> simp [hv' x r, hx]
    rw [h3]
    exact hasDerivAt_const _ _
  have h4 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := μ)
    (f := S.indicator (1 : E → ℂ)) (f' := fun _ => 0) (g := f) (g' := fun x => fderiv ℝ f x v)
    (B := ContinuousLinearMap.mul ℝ ℂ) (by simp) (h1 _ hf') (h1 _ hf) (fun x _ => h2 x)
    fun x _ => (hd x).hasFDerivAt.hasLineDerivAt v
  rw [← integral_indicator hS]
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (h4.trans (by simp))
  by_cases hx : x ∈ S <;> simp [hx]

end HTProof
end
