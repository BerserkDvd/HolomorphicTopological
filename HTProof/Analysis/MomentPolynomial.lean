module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Basic

/-!
# Integrals of products of linear forms are polynomials

Layer A of `SPEC.md`: no graph and no field appears here.

`polynomial_integral_prod`: let `g_i` be continuous functions on `X` and `w` a continuous
weight such that `|w| (∑_i |g_i|)^d` is integrable for every `d`. For a list of rows `c`, the
integral of `w` times the product of the linear forms `∑_i c_i v_i g_i` in the variables `v` is
the value at `v` of a homogeneous polynomial whose degree is the length of the list.
-/

@[expose] public section

namespace HTProof

open MeasureTheory

theorem polynomial_integral_prod {X σ : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [Fintype σ] (μ : Measure X) (g : σ → X → ℂ)
    (hg : ∀ i, Continuous (g i)) :
    ∀ (cs : List (σ → ℂ)) (w : X → ℂ), Continuous w →
      (∀ d : ℕ, Integrable (fun x => ‖w x‖ * (∑ i, ‖g i x‖) ^ d) μ) →
      (∀ v : σ → ℂ,
        Integrable (fun x => w x * (cs.map fun c => ∑ i, c i * v i * g i x).prod) μ) ∧
      ∃ P : MvPolynomial σ ℂ, P.IsHomogeneous cs.length ∧
        ∀ v : σ → ℂ, ∫ x, w x * (cs.map fun c => ∑ i, c i * v i * g i x).prod ∂μ
          = MvPolynomial.eval v P := by
  intro cs
  induction cs with
  | nil =>
    intro w hw hK
    have hint : Integrable w μ := by
      have h := hK 0
      simp only [pow_zero, mul_one] at h
      exact (integrable_norm_iff hw.aestronglyMeasurable).mp h
    refine ⟨fun v => by simpa using hint, MvPolynomial.C (∫ x, w x ∂μ),
      MvPolynomial.isHomogeneous_C σ _, fun v => by simp⟩
  | cons c cs ih =>
    intro w hw hK
    have hK' : ∀ i d, Integrable (fun x => ‖w x * g i x‖ * (∑ j, ‖g j x‖) ^ d) μ := by
      intro i d
      refine (hK (d + 1)).mono' ((hw.mul (hg i)).norm.mul
        ((continuous_finsetSum _ fun j _ => (hg j).norm).pow d)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      have hG : 0 ≤ ∑ j, ‖g j x‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
      have hi : ‖g i x‖ ≤ ∑ j, ‖g j x‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (g j x)) (Finset.mem_univ i)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hG d)), norm_mul,
        pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hi (pow_nonneg hG d)
    have hih := fun i => ih (fun x => w x * g i x) (hw.mul (hg i)) (hK' i)
    choose hint P hP heval using hih
    have hpt : ∀ (v : σ → ℂ) (x : X),
        w x * ((c :: cs).map fun c => ∑ i, c i * v i * g i x).prod
          = ∑ i, (c i * v i)
            * (w x * g i x * (cs.map fun c => ∑ i, c i * v i * g i x).prod) := by
      intro v x
      rw [List.map_cons, List.prod_cons, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    refine ⟨fun v => ?_, ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i * P i, ?_, fun v => ?_⟩
    · simp only [hpt]
      exact integrable_finsetSum _ fun i _ => (hint i v).const_mul _
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
      have h := ((MvPolynomial.isHomogeneous_C σ (c i)).mul
        (MvPolynomial.isHomogeneous_X ℂ i)).mul (hP i)
      rwa [show 0 + 1 + cs.length = (c :: cs).length by simp [add_comm]] at h
    · simp only [hpt]
      rw [integral_finsetSum _ fun i _ => (hint i v).const_mul _]
      simp only [integral_const_mul, heval, map_sum, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X]

end HTProof
