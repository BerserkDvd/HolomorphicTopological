module

public import HTProof.Analysis.SmoothFamily
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Uniform bounds for families of test functions

Layer A, for statement U8 of `SPEC.md`, section 3. Let `K_t` be integrable kernels and `weight t`
positive numbers. Suppose that for every smooth function `g` with bounded derivatives the integrals
`∫ g K_t` are bounded by a constant times `weight t`. Then for a family of functions `f_i` with
uniformly bounded derivatives there is one constant for all `i` (`uniform`).

The proof applies the theorem of Banach and Steinhaus to the functionals `w ↦ ∫ (∑_i w_i f_i) K_t`
on `ℓ¹` (`pairing`).
-/

@[expose] public section
noncomputable section

namespace HTProof.SmoothFamily

open MeasureTheory Filter Topology
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f : I → E → ℂ} (hf : Family f) {μ : Measure E} {K : E → ℂ} (hK : Integrable K μ)

include hf hK

/-- The product of a combination `∑_i w_i f_i` and an integrable kernel is integrable. -/
theorem integrable_mix (w : Weights I) :
    Integrable (fun x => combine f w x * K x) μ := by
  obtain ⟨C,_,h⟩ := combine_bound hf
  exact hK.bdd_mul (combine_smooth hf w).1.continuous.aestronglyMeasurable
    (.of_forall (h w))

/-- The continuous linear functional `w ↦ ∫ (∑_i w_i f_i) K dμ` on `ℓ¹`. -/
def pairing (hf : Family f) (hK : Integrable K μ) : Weights I →L[ℂ] ℂ := by
  let A : Weights I →ₗ[ℂ] ℂ := {
    toFun := fun w => ∫ x, combine f w x * K x ∂μ
    map_add' := fun v w => by
      rw [← integral_add (integrable_mix hf hK v) (integrable_mix hf hK w)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [combine,lp.coeFn_add,Pi.add_apply,add_mul,
        (summable hf v x).tsum_add (summable hf w x)]
    map_smul' := fun c w => by
      simp only [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [combine,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left] }
  let C := (combine_bound hf).choose
  have h := (combine_bound hf).choose_spec.2
  refine A.mkContinuous (C * ∫ x, ‖K x‖ ∂μ) fun w => ?_
  change ‖∫ x, combine f w x * K x ∂μ‖ ≤ _
  rw [mul_comm _ ‖w‖,← mul_assoc,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hK.norm.const_mul _) (.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h w x) (norm_nonneg _)

/-- The value of the functional `pairing` at the weights `w` is the integral `∫ (∑_i w_i f_i) K dμ`.
-/
theorem pairing_apply (w : Weights I) :
    pairing hf hK w = ∫ x, combine f w x * K x ∂μ := rfl

omit hK in
/-- **A bound for every smooth function gives a uniform bound for a family.** If for every smooth
function `g` with bounded derivatives there is a constant `C` with `|∫ g K_t| ≤ C · weight t` for
all `t`, then for a family `f_i` with uniformly bounded derivatives one constant is enough for all
`i`. -/
theorem uniform {D : Type} (kernel : D → E → ℂ) (h : ∀ t, Integrable (kernel t) μ)
    (weight : D → ℝ) (hw : ∀ t, 0 < weight t)
    (bound : ∀ g, Enveloped (fun _ => 1) g → ∃ C : ℝ, ∀ t,
      ‖∫ x, g x * kernel t x ∂μ‖ ≤ C * weight t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t i, ‖∫ x, f i x * kernel t x ∂μ‖ ≤ C * weight t := by
  let L := fun t => ((weight t : ℂ)⁻¹) • pairing hf (h t)
  have hn (t) (w : Weights I) : ‖L t w‖ =
      ‖∫ x, combine f w x * kernel t x ∂μ‖ / weight t := by
    rw [show L t w = ((weight t : ℂ)⁻¹) * pairing hf (h t) w from rfl,
      norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (hw t).le,
      pairing_apply,div_eq_inv_mul]
  obtain ⟨C,hC⟩ := banach_steinhaus (g := L) (by
    intro w
    obtain ⟨M,hM⟩ := bound _ (combine_smooth hf w)
    exact ⟨M,fun t => by rw [hn]; exact (div_le_iff₀ (hw t)).mpr (hM t)⟩)
  refine ⟨|C|,abs_nonneg _,fun t i => ?_⟩
  have hs := (L t).le_of_opNorm_le ((hC t).trans (le_abs_self C))
    (lp.single 1 i (1 : ℂ))
  rw [hn,combine_single,lp.norm_single (by simp),norm_one,mul_one] at hs
  exact (div_le_iff₀ (hw t)).mp hs

end HTProof.SmoothFamily
end
