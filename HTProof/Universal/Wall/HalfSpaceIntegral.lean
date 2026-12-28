module

public import HTProof.Universal.VertexDerivative
public import HTProof.Universal.Wall.StepAdditivity
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The integral of a single vertex with a step function

Layer U, for statement D13 of `SPEC.md`. The bulk is `ℂ^h × ℝ^(t+1)`, and the wall is where the last
real coordinate, the height, is zero. For a graph with a single vertex and a test form `a` let
`stepVertex s a` be the integral of `a` over the position of the vertex, times the step function
which is `s false` below the wall and `s true` above it. If `s` is the indicator function of one
side, this is the integral over a half space.

The holomorphic derivatives are along the wall. So the integral of a total holomorphic derivative
over a half space is zero, without a boundary term (`stepVertex_wirt`). Therefore the integral of a
local operator over a half space depends only on its class modulo total derivatives
(`Fields/Wall/SideIntegral.lean`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory Graph
open scoped Classical

variable {h t : ℕ} (s s' : Bool → ℂ)

/-- **The integral of a single vertex with a step function** of the height, which is `s false` below
the wall and `s true` above it. -/
def stepVertex (a : TestForm 1 (h+0) (t+1)) : ℂ := vertexIntegral (stepMap (fun _ => s) 1 a)

theorem stepVertex_eq (a : TestForm 1 (h+0) (t+1)) :
    stepVertex s a = ∫ x, s (decide (0 < height (x 0))) * vertexDensity a x := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [vertexDensity, stepMap, weightMap, Steps.weight, Fin.prod_univ_one, map_smul,
    smul_eq_mul]

theorem step_integrable {f : (Fin 1 → Space (h+0) (t+1)) → ℂ} (hf : Integrable f) :
    Integrable fun x => s (decide (0 < height (x 0))) * f x := by
  obtain ⟨C, hC⟩ := weight_bounded (h := h) (t := t) fun r : Fin 1 → Bool => s (r 0)
  exact hf.bdd_mul (weight_measurable fun r : Fin 1 → Bool => s (r 0)).aestronglyMeasurable
    (.of_forall hC)

theorem stepVertex_one (a : TestForm 1 (h+0) (t+1)) :
    stepVertex (fun _ => 1) a = vertexIntegral a := by
  simp only [stepVertex_eq, one_mul]
  rfl

theorem stepVertex_smul (c : ℂ) (a : TestForm 1 (h+0) (t+1)) :
    stepVertex s (c • a) = c * stepVertex s a := by
  rw [stepVertex_eq, stepVertex_eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [vertexDensity, Pi.smul_apply, map_smul, smul_eq_mul]
  ring

theorem stepVertex_add {a : TestForm 1 (h+0) (t+1)} (ha : IsTestData a) :
    stepVertex (s + s') a = stepVertex s a + stepVertex s' a := by
  simp only [stepVertex_eq, Pi.add_apply, add_mul]
  exact integral_add (step_integrable s (vertex_integrable ha))
    (step_integrable s' (vertex_integrable ha))

theorem stepVertex_sum {ι : Type} (S : Finset ι) (a : ι → TestForm 1 (h+0) (t+1))
    (ha : ∀ i, IsTestData (a i)) :
    stepVertex s (∑ i ∈ S, a i) = ∑ i ∈ S, stepVertex s (a i) := by
  simp only [stepVertex_eq]
  rw [← integral_finsetSum S fun i _ => step_integrable s (vertex_integrable (ha i))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [vertexDensity, Finset.sum_apply, map_sum, Finset.mul_sum]

/-- The integral over a half space of a derivative along the wall is zero. -/
theorem integral_step_fderiv {f : (Fin 1 → Space (h+0) (t+1)) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) {v : Fin 1 → Space (h+0) (t+1)} (hv : height (v 0) = 0) :
    Integrable (fun x => s (decide (0 < height (x 0))) * fderiv ℝ f x v) ∧
      ∫ x, s (decide (0 < height (x 0))) * fderiv ℝ f x v = 0 := by
  have h1 := step_integrable s (((hf.continuous_fderiv (by simp)).clm_apply
    continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v))
  refine ⟨h1, ?_⟩
  -- the step function is constant along `v`
  have h2 (x : Fin 1 → Space (h+0) (t+1)) :
      HasLineDerivAt ℝ (fun x => s (decide (0 < height (x 0)))) 0 x v := by
    have h3 (τ : ℝ) : height ((x + τ • v) 0) = height (x 0) := by
      change height (x 0) + τ * height (v 0) = _
      rw [hv, mul_zero, add_zero]
    unfold HasLineDerivAt
    simp only [h3]
    exact hasDerivAt_const _ _
  simpa using integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f' := fun _ => 0) (g := f) (g' := fun x => fderiv ℝ f x v) (B := ContinuousLinearMap.mul ℝ ℂ)
    (by simp) h1 (step_integrable s (hf.continuous.integrable_of_hasCompactSupport hc))
    (fun x _ => h2 x) fun x _ => (hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v

/-- **Integration by parts on a half space.** The holomorphic derivatives are along the wall. -/
theorem stepVertex_wirt {a : TestForm 1 (h+0) (t+1)} (ha : IsTestData a) (j : Fin (h+0)) :
    stepVertex s (partialJet (fun _ => 0) [(0, j)] a) = 0 := by
  let c := fun I : Finset (PosDir 1 (h+0) (t+1)) => Grassmann.coeff ∅ (fibreMap 1 0 (h+0) (t+1)
    (posEmbed (partialPull (fun _ => (0 : Fin 1)) (Grassmann.monomial I))))
  have h1 (x : Fin 1 → Space (h+0) (t+1)) : vertexDensity (partialJet (fun _ => 0) [(0, j)] a) x =
      ∑ I, wirt 0 j (Form.coeff I a) x * c I := by
    have hx : x ∘ (fun _ : Fin 1 => 0) = x := funext fun i => congrArg x (Subsingleton.elim 0 i)
    simp only [vertexDensity, partialJet, hx, map_sum, map_smul, smul_eq_mul]
    rfl
  have h2 (I) : Integrable (fun x : Fin 1 → Space (h+0) (t+1) =>
      s (decide (0 < height (x 0))) * wirt 0 j (Form.coeff I a) x) ∧ ∫ x : Fin 1 →
        Space (h+0) (t+1), s (decide (0 < height (x 0))) * wirt 0 j (Form.coeff I a) x = 0 := by
    have h3 := integral_step_fderiv s (ha.1 I) (ha.single_compact I)
      (v := (wirtFrame 1 _ _).re (0, j)) (by simp [wirtFrame, height])
    have h4 := integral_step_fderiv s (ha.1 I) (ha.single_compact I)
      (v := (wirtFrame 1 _ _).im (0, j)) (by simp [wirtFrame, height])
    simp only [wirt_eq, Frame.deriv, mul_add, mul_left_comm _ Complex.I]
    refine ⟨h3.1.add (h4.1.const_mul _), ?_⟩
    rw [integral_add h3.1 (h4.1.const_mul _), integral_const_mul, h3.2, h4.2, mul_zero, add_zero]
  rw [stepVertex_eq]
  simp only [h1, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun I _ => (h2 I).1.mul_const _]
  exact Finset.sum_eq_zero fun I _ => by rw [integral_mul_const, (h2 I).2, zero_mul]

end HTProof
end
