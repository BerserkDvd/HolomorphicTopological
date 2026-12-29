module

public import HTProof.Analysis.Leibniz
public import HTProof.Analysis.FibreIntegral

/-!
# Stokes' theorem for smooth forms with compact support

Layer A, for statement D8 of `SPEC.md`, section 7. The differential `d` is taken along the
directions of a frame, which can be complex, for example `∂/∂x̄`.

* `Form.d_mul_involute`: the Leibniz rule `d(a b) = da b + ā db`, where `ā` is the grade involution
  of `a`. The form `a` need not have a definite degree.
* `Form.integral_frameDeriv_compact`: the integral of the derivative of a smooth function with
  compact support along a direction of the frame is zero.
* `Form.integral_trace_d_zero`: for a smooth form `a` with compact support and a linear functional
  `l` on the Grassmann algebra the integral of `l(da)` is zero.
-/

@[expose] public section
noncomputable section
namespace HTProof
open MeasureTheory

namespace Form

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LinearOrder J] [Fintype J]

/-- **The Leibniz rule for two forms of any degrees**: `d(a b) = da b + ā db` with the grade
involution `ā` of `a`. -/
theorem d_mul_involute (F : Frame E J) {a b : Form E J} {x : E}
    (ha : DiffAt a x) (hb : DiffAt b x) :
    d F (a*b) x = d F a x * b x + Grassmann.involute (a x) * d F b x := by
  have h : ∑ j, Grassmann.θ j * (a x * mapCoeff (F.deriv j) b x)
      = Grassmann.involute (a x) * d F b x := by
    simp only [d,dOn,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc,Grassmann.θ_mul,mul_assoc]
  simp only [d,dOn,mapCoeff_deriv_mul F _ ha hb,mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [LinearOrder J] [Fintype J] in
/-- The derivative of a smooth function with compact support along a direction of a frame is
integrable, and its integral is zero. -/
theorem integral_frameDeriv_compact (F : Frame E J) (j : J) {f : E → ℂ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    Integrable (F.deriv j f) μ ∧ (∫ x, F.deriv j f x ∂μ) = 0 := by
  have hint (v : E) : Integrable (fun x => fderiv ℝ f x v) μ :=
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hz (v : E) : (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (𝕜 := ℂ)
      (f := fun _ => (1 : ℂ)) (g := f) (v := v) (by simp) (by simpa using hint v)
      (by simpa using hs.continuous.integrable_of_hasCompactSupport (μ := μ) hc)
      (fun _ _ => differentiableAt_const _) (fun x _ => hs.differentiable (by simp) x)
    simpa using h
  unfold Frame.deriv
  exact ⟨(hint _).add ((hint _).const_mul _), by
    rw [integral_add (hint _) ((hint _).const_mul _),integral_const_mul,hz,hz,mul_zero,add_zero]⟩

/-- **Stokes' theorem.** For a smooth form `a` with compact support every linear functional of `da`
has the integral zero. -/
theorem integral_trace_d_zero (F : Frame E J) (a : Form E J) (l : Grassmann J →ₗ[ℂ] ℂ)
    (hs : ∀ I, ContDiff ℝ (⊤ : ℕ∞) (coeff I a))
    (hc : ∀ I, HasCompactSupport (coeff I a)) :
    (∫ x, l (d F a x) ∂μ) = 0 := by
  classical
  have he : (fun x => l (d F a x)) =
      fun x => ∑ j, ∑ I, l (Grassmann.θ j * Grassmann.monomial I) * F.deriv j (coeff I a) x := by
    funext x
    simp only [d,dOn,mapCoeff,ofCoeff,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,mul_comm]
  rw [he,integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun I _ =>
    (integral_frameDeriv_compact μ F j (hs I) (hc I)).1.const_mul _)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_finsetSum _ (fun I _ => (integral_frameDeriv_compact μ F j (hs I) (hc I)).1.const_mul _)]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [integral_const_mul,(integral_frameDeriv_compact μ F j (hs I) (hc I)).2,mul_zero]

end Form
end HTProof
end
