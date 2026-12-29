module

public import HTProof.Analysis.FibreEnvelope

/-!
# Gaussian functions whose centre moves

Layer A, for statement U8(d) of `SPEC.md`. The function `exp(-c |A(x, y)|²)` of `y` has a centre
which depends linearly on `x`. If the linear map `A` is injective in `y`, this function is an
envelope which is integrable along the fibres (`FibreEnvelope.linear`): its integrals over `y` have
a bound which does not depend on `x`. No decay in `x` is needed.
-/

@[expose] public section
noncomputable section
namespace HTProof.FibreEnvelope
open MeasureTheory Filter Topology

variable {E X W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (μ : Measure X) [μ.IsAddHaarMeasure] {g : E × X → ℝ} {c : ℝ}

/-- A function which is bounded by a Gaussian in `L x + y` is an envelope which is integrable along
the fibres. -/
theorem moving (L : E →L[ℝ] X) (hc : 0 < c) (hg : ∀ p, 0 ≤ g p)
    (hb : ∀ x y, g (x,y) ≤ Real.exp (-c * ‖L x + y‖^2)) :
    FibreEnvelope μ g := by
  refine ⟨hg,fun x => ?_,?_⟩
  · let R := ‖L x‖+1
    refine ⟨{z | ‖L z‖ < R},_,(L.continuous.norm.continuousAt.eventually
      (gt_mem_nhds (show ‖L x‖ < R by unfold R; linarith))),integrable_exp_norm μ (2*c*R) hc,
      fun z hz y => ?_⟩
    refine (hb z y).trans (Real.exp_le_exp.mpr ?_)
    have h : ‖y‖ ≤ ‖L z + y‖ + R := by
      have h' := norm_sub_le (L z + y) (L z)
      rw [add_sub_cancel_left] at h'
      exact h'.trans (add_le_add_right (le_of_lt hz) _)
    have hr : 0 ≤ R := by unfold R; positivity
    have ha : ‖y‖^2 ≤ ‖L z + y‖^2 + 2*R*‖y‖ := by
      nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg y),sq_nonneg (‖y‖ - ‖L z + y‖)]
    linarith [mul_le_mul_of_nonneg_left ha hc.le]
  · let f := fun y : X => Real.exp (-c * ‖y‖^2)
    have hi : Integrable f μ := by simpa [f] using integrable_exp_norm μ 0 hc
    exact ⟨∫ y, f y ∂μ,integral_nonneg (fun y => (Real.exp_pos _).le),fun x =>
      ⟨fun y => f (L x + y),hi.comp_add_left _,hb x,(integral_add_left_eq_self f (L x) (μ := μ)).le⟩⟩

variable [FiniteDimensional ℝ W]

/-- The same for `exp(-c |A(x, y)|²)`, if the linear map `A` is injective in `y`. -/
theorem linear (A : E × X →L[ℝ] W) (hc : 0 < c)
    (hi : Function.Injective fun y => A (0,y)) :
    FibreEnvelope μ (fun p => Real.exp (-c * ‖A p‖^2)) := by
  let T := A.comp (ContinuousLinearMap.inr ℝ E X)
  obtain ⟨R,hR⟩ := T.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := R.toContinuousLinearMap
  let L := (B.comp A).comp (ContinuousLinearMap.inl ℝ E X)
  have hr (x : E) (y : X) : L x + y = B (A (x,y)) := by
    have h : B (A (0,y)) = y := LinearMap.congr_fun hR y
    conv_lhs => arg 2; rw [← h]
    change B (A (x,0)) + _ = _
    rw [← map_add,← map_add]
    simp
  refine moving μ L (show 0 < c / (‖B‖ + 1)^2 by positivity)
    (fun p => (Real.exp_pos _).le) (fun x y => Real.exp_le_exp.mpr ?_)
  rw [hr]
  have hle : ‖B (A (x,y))‖ ≤ (‖B‖+1)*‖A (x,y)‖ :=
    (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [neg_mul,neg_mul,neg_le_neg_iff,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) hc.le
  rw [mul_pow] at h
  linarith

end HTProof.FibreEnvelope
end
