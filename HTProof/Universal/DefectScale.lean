module

public import HTProof.Universal.DefectSharp
public import HTProof.Universal.DefectFlux

/-!
# Uniform estimates on rescaled mixed faces

Section 7, U8(d). Removing a Schwinger generator gives one extra
square root in the estimate. The surface Jacobian then leaves the
whole-graph excess. The dominating function is independent of scale.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology

variable {m b : ℕ} {E : Type} [MeasureSpace E]
  {F : E × Times (m+1) → ℂ}

theorem Sharp.face_bound (hf : Sharp (b+1) F) (c : ℂ) (e : Fin (m+1)) :
    ∃ B : Times m → ℝ, IntegrableOn B (timeCube m) volume ∧
      ∀ L : ℝ, 0 < L → L ≤ 1 → ∀ u ∈ timeCube m,
        ‖L ^ m • face c F e L (L • u)‖ ≤ B u * Real.sqrt L ^ b := by
  obtain ⟨C,h0,h⟩ := hf.gain
  refine ⟨fun u => (‖c‖*C) * ∏ j, u j ^ exponent m,
    (integrableOn_prod_rpow m (exponent_gt m)).const_mul _,fun L hL hl u hu => ?_⟩
  have hp := faceTimes_pos e hu
  have hm (i) : faceTimes e u i ≤ faceTimes e u e := by
    revert i
    rw [Fin.forall_iff_succAbove e]
    refine ⟨le_rfl,fun j => ?_⟩
    rw [faceTimes_succAbove,faceTimes_same]
    exact (hu j (Set.mem_univ _)).2
  have hu' : L • faceTimes e u ∈ timeCube (m+1) := fun i _ =>
    ⟨mul_pos hL (hp i),(mul_le_mul_of_nonneg_left (hm i) hL.le).trans (by simpa [faceTimes_same])⟩
  have he : ∏ i, faceTimes e u i ^ exponent m = ∏ j, u j ^ exponent m := by
    rw [Fin.prod_univ_succAbove _ e]
    simp only [faceTimes_same,faceTimes_succAbove,Real.one_rpow,one_mul]
  rw [mul_right_comm,← he]
  refine le_prod_rpow_of_forall_le_sqrt (norm_nonneg _) (by positivity)
    _ hp fun i => ?_
  have hh := h _ hu' e (fun j => mul_le_mul_of_nonneg_left (hm j) hL.le) i
  simp only [Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,faceTimes_same,mul_one,Real.sqrt_mul hL.le] at hh
  rw [face,insertNth_scale,norm_smul,Real.norm_of_nonneg (pow_nonneg hL.le _),norm_mul]
  apply le_of_mul_le_mul_right _ hL
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hh (norm_nonneg c)).trans_eq ?_)
  · ring
  · rw [pow_succ (Real.sqrt L)]
    conv_rhs => arg 2; rw [← Real.sq_sqrt hL.le]
    ring

theorem Sharp.flux_bound (hf : Sharp (b+1) F) (c : ℂ) (e : Fin (m+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ 1 →
      ‖∫ x in cube m L, face c F e L x‖ ≤ C * Real.sqrt L ^ b := by
  obtain ⟨B,hi,h⟩ := hf.face_bound c e
  refine ⟨∫ u in timeCube m, ‖B u‖,integral_nonneg (fun _ => norm_nonneg _),fun L hL hl => ?_⟩
  rw [cube,setIntegral_cube_scale _ hL,← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.norm.mul_const _) ?_
  refine (ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall fun u hu => ?_)
  exact (h L hL hl u hu).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

theorem Sharp.flux_small (hf : Sharp (b+1) F) (hb : 0 < b) (c : ℂ) (e : Fin (m+1)) :
    Tendsto (fun L => ∫ x in cube m L, face c F e L x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,h⟩ := hf.flux_bound c e
  have ht := ((Real.continuous_sqrt.tendsto 0).pow b).const_mul C
  rw [Real.sqrt_zero,zero_pow hb.ne',mul_zero] at ht
  refine squeeze_zero_norm' ?_ (ht.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with L hL
  exact h L hL.1 hL.2

end HTProof.Graph.Defect
end
