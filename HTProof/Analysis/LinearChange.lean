module

public import HTProof.Analysis.FibreIntegral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Linear changes of variables which preserve the measure

Layer A of `SPEC.md`: no graph and no field appears here.

A linear automorphism whose determinant has modulus one preserves a Haar measure, so integrals
are invariant under it (`integral_comp_linearEquiv`, `Grassmann.integral_comp_linearEquiv`).
Two ways to see that the modulus is one without computing the determinant: the map is an
involution (`abs_det_of_involutive`), or its inverse is its conjugate by an involution
(`abs_det_of_conj`).
-/

@[expose] public section

namespace HTProof

open MeasureTheory

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The determinant of a linear involution has modulus one. -/
theorem abs_det_of_involutive (f : E →ₗ[ℝ] E) (hf : ∀ x, f (f x) = x) :
    |LinearMap.det f| = 1 := by
  have h : LinearMap.det f * LinearMap.det f = 1 := by
    rw [← LinearMap.det_comp, show f ∘ₗ f = LinearMap.id from LinearMap.ext hf,
      LinearMap.det_id]
  rcases mul_self_eq_one_iff.mp h with h | h <;> simp [h]

/-- If the inverse `g` of `f` is the conjugate of `f` by an involution, the determinant of `f`
has modulus one. -/
theorem abs_det_of_conj (f g C : E →ₗ[ℝ] E) (hfg : ∀ x, f (g x) = x) (hC : ∀ x, C (C x) = x)
    (hg : ∀ x, g x = C (f (C x))) : |LinearMap.det f| = 1 := by
  have h1 : LinearMap.det f * LinearMap.det g = 1 := by
    rw [← LinearMap.det_comp, show f ∘ₗ g = LinearMap.id from LinearMap.ext hfg,
      LinearMap.det_id]
  have h2 : LinearMap.det C * LinearMap.det C = 1 := by
    rw [← LinearMap.det_comp, show C ∘ₗ C = LinearMap.id from LinearMap.ext hC,
      LinearMap.det_id]
  have h3 : LinearMap.det g = LinearMap.det C * LinearMap.det f * LinearMap.det C := by
    rw [← LinearMap.det_comp, ← LinearMap.det_comp]
    congr 1
    exact LinearMap.ext hg
  have h4 : LinearMap.det f * LinearMap.det f = 1 := by
    rw [h3] at h1
    linear_combination h1 - LinearMap.det f * LinearMap.det f * h2
  rcases mul_self_eq_one_iff.mp h4 with h | h <;> simp [h]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- A linear map whose determinant has modulus one preserves a Haar measure. -/
theorem measurePreserving_of_abs_det (μ : Measure E) [μ.IsAddHaarMeasure] (f : E →ₗ[ℝ] E)
    (hdet : |LinearMap.det f| = 1) : MeasurePreserving f μ μ := by
  have h0 : LinearMap.det f ≠ 0 := fun h => by
    rw [h] at hdet
    simp at hdet
  refine ⟨f.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ h0, abs_inv, hdet]
  simp

/-- The integral is invariant under a linear automorphism whose determinant has modulus one.
No integrability is needed. -/
theorem integral_comp_linearEquiv (μ : Measure E) [μ.IsAddHaarMeasure] (f : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det (f : E →ₗ[ℝ] E)| = 1) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (g : E → G) : ∫ x, g (f x) ∂μ = ∫ x, g x ∂μ := by
  have hmp : MeasurePreserving
      (f.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv : E → E) μ μ :=
    measurePreserving_of_abs_det μ (f : E →ₗ[ℝ] E) hdet
  exact hmp.integral_comp' g

/-- The integral after a linear automorphism: the factor is the inverse of the modulus of its
determinant. No integrability is needed. -/
theorem integral_comp_linearEquiv_det (μ : Measure E) [μ.IsAddHaarMeasure] (f : E ≃ₗ[ℝ] E)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : E → G) :
    ∫ x, g (f x) ∂μ = |(LinearMap.det (f : E →ₗ[ℝ] E))⁻¹| • ∫ x, g x ∂μ := by
  have hdet : LinearMap.det (f : E →ₗ[ℝ] E) ≠ 0 := (LinearEquiv.isUnit_det' f).ne_zero
  have hmap : Measure.map (f : E → E) μ
      = ENNReal.ofReal |(LinearMap.det (f : E →ₗ[ℝ] E))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have hemb : MeasurableEmbedding (f : E → E) :=
    f.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  calc ∫ x, g (f x) ∂μ = ∫ y, g y ∂(Measure.map (f : E → E) μ) := (hemb.integral_map g).symm
    _ = |(LinearMap.det (f : E →ₗ[ℝ] E))⁻¹| • ∫ y, g y ∂μ := by
        rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Integrability is preserved by a linear automorphism. -/
theorem integrable_comp_linearEquiv (μ : Measure E) [μ.IsAddHaarMeasure] (f : E ≃ₗ[ℝ] E)
    {G : Type*} [NormedAddCommGroup G] {g : E → G} (hg : Integrable g μ) :
    Integrable (fun x => g (f x)) μ := by
  have hdet : LinearMap.det (f : E →ₗ[ℝ] E) ≠ 0 := (LinearEquiv.isUnit_det' f).ne_zero
  have hmap : Measure.map (f : E → E) μ
      = ENNReal.ofReal |(LinearMap.det (f : E →ₗ[ℝ] E))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have hemb : MeasurableEmbedding (f : E → E) :=
    f.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h : Integrable g (Measure.map (f : E → E) μ) := by
    rw [hmap]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  exact (hemb.integrable_map_iff).mp h

/-- The integral over a product after a dilation of the first factor. No integrability is
needed. -/
theorem integral_prod_smul_fst {E₂ : Type*} [MeasurableSpace E₂] (μ : Measure E)
    [μ.IsAddHaarMeasure] (ν : Measure E₂) [SFinite ν] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {r : ℝ} (hr : r ≠ 0) (g : E × E₂ → G) :
    ∫ p, g (r • p.1, p.2) ∂(μ.prod ν)
      = |(r ^ Module.finrank ℝ E)⁻¹| • ∫ p, g p ∂(μ.prod ν) := by
  obtain ⟨e, he⟩ : ∃ e : E × E₂ ≃ᵐ E × E₂, e
      = (MeasurableEquiv.smul₀ r hr).prodCongr (MeasurableEquiv.refl E₂) := ⟨_, rfl⟩
  have hcoe : ∀ p : E × E₂, e p = (r • p.1, p.2) := fun p => by
    rw [he]
    rfl
  have hfun : (e : E × E₂ → E × E₂) = Prod.map (fun x : E => r • x) (id : E₂ → E₂) :=
    funext hcoe
  have hmap : Measure.map (e : E × E₂ → E × E₂) (μ.prod ν)
      = ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • μ.prod ν := by
    rw [hfun, ← Measure.map_prod_map μ ν (measurable_const_smul r) measurable_id, Measure.map_id,
      Measure.map_addHaar_smul μ hr, Measure.prod_smul_left]
  calc ∫ p, g (r • p.1, p.2) ∂(μ.prod ν) = ∫ p, g (e p) ∂(μ.prod ν) := by simp only [hcoe]
    _ = ∫ q, g q ∂(Measure.map (e : E × E₂ → E × E₂) (μ.prod ν)) :=
        (e.measurableEmbedding.integral_map g).symm
    _ = |(r ^ Module.finrank ℝ E)⁻¹| • ∫ q, g q ∂(μ.prod ν) := by
        rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The integral of a function with values in a Grassmann algebra is invariant under a linear
automorphism whose determinant has modulus one. -/
theorem Grassmann.integral_comp_linearEquiv {J : Type*} [LinearOrder J] [Fintype J]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E ≃ₗ[ℝ] E)
    (hdet : |LinearMap.det (f : E →ₗ[ℝ] E)| = 1) (F : E → Grassmann J) :
    Grassmann.integral μ (fun x => F (f x)) = Grassmann.integral μ F := by
  simp only [Grassmann.integral]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [HTProof.integral_comp_linearEquiv μ f hdet (fun x => Grassmann.coeff I (F x))]

end

end HTProof
