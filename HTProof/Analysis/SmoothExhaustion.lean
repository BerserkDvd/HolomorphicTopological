module

public import HTProof.Analysis.SmoothFamily

/-!
# Rescaled cutoff functions

Layer A, for statement U8 of `SPEC.md`, section 3. For a function `f` on a normed space let
`dilate f j` be the function `f(x/(j+1))`. If `f` is a cutoff function which is one near zero, the
sets on which these functions are one exhaust the space.

* If `f` is continuous, they tend to `f(0)` at every point for `j → ∞` (`dilate_limit`).
* If all derivatives of `f` are bounded, their derivatives of every order are bounded uniformly in
  `j` (`dilate_family`).
* They are smooth, or have compact support, if `f` has this property (`dilate_smooth`,
  `dilate_compact`).
-/

@[expose] public section
noncomputable section

namespace HTProof.SmoothFamily

open MeasureTheory Filter Topology
open scoped Classical


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℂ} {g : E → ℝ}

/-- The rescaled function `f(x/(j+1))`. -/
def dilate (f : E → ℂ) (j : ℕ) (x : E) := f ((1 / ((j : ℝ)+1)) • x)

/-- If all derivatives of `f` are bounded by multiples of `e^(-g)` with `g ≥ 0`, they are
bounded. -/
theorem forget_decay (hf : Enveloped (fun x => Real.exp (-g x)) f) (hg : ∀ x, 0 ≤ g x) :
    Enveloped (fun _ => 1) f := by
  refine ⟨hf.1,fun k => ?_⟩
  obtain ⟨C,hC⟩ := hf.2 k
  refine ⟨|C|,fun x => (hC x).trans ?_⟩
  exact mul_le_mul (le_abs_self _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hg x)))
    (Real.exp_pos _).le (abs_nonneg _)

/-- The rescaled function of a smooth function is smooth. -/
theorem dilate_smooth (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (dilate f j) :=
  hf.comp (contDiff_const.smul contDiff_id)

/-- The rescaled function of a function with compact support has compact support. -/
theorem dilate_compact (hf : HasCompactSupport f) (j : ℕ) :
    HasCompactSupport (dilate f j) :=
  hf.comp_homeomorph (Homeomorph.smulOfNeZero (1 / ((j : ℝ)+1)) (by positivity))

/-- **The derivatives of the rescaled functions are bounded uniformly in `j`**, if all derivatives
of `f` are bounded. -/
theorem dilate_family (hf : Enveloped (fun _ => 1) f) : Family (dilate f) := by
  refine ⟨dilate_smooth hf.1,fun k => ?_⟩
  obtain ⟨C,hC⟩ := hf.2 k
  refine ⟨|C|,abs_nonneg _,fun j x => ?_⟩
  let A := (1 / ((j : ℝ)+1)) • ContinuousLinearMap.id ℝ E
  have hA : ‖A‖ ≤ 1 := by
    unfold A
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (div_le_self zero_le_one (by simp))).trans
      ContinuousLinearMap.norm_id_le
  change ‖iteratedFDeriv ℝ k (f ∘ A) x‖ ≤ _
  rw [A.iteratedFDeriv_comp_right hf.1 x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hA))).trans ?_
  exact (by simpa only [mul_one] using hC (A x) : ‖_‖ ≤ C).trans (le_abs_self _)

/-- If `f` is continuous, the rescaled functions tend to `f(0)` at every point for `j → ∞`. -/
theorem dilate_limit (hf : Continuous f) (x : E) :
    Tendsto (fun j => dilate f j x) atTop (𝓝 (f 0)) := by
  have h : Tendsto (fun j : ℕ => (1 / ((j : ℝ)+1)) • x) atTop (𝓝 (0 : E)) := by
    simpa only [zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul (tendsto_const_nhds (x := x))
  exact (hf.tendsto _).comp h

end HTProof.SmoothFamily
end
