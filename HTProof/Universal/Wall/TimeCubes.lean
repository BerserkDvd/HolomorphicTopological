module

public import HTProof.Universal.DefectLimits
public import HTProof.Universal.GraphBox

/-!
# Integrals over cubes of times

Layer U, for statement D13 of `SPEC.md`. No field appears here, and of a graph only the times of its
edges. `cube N L` is the set of the times `u` with `0 < u i ≤ L`.

* The integral over the box `ε ≤ u i ≤ L` tends for `ε → 0` to the integral over the cube
  (`tendsto_box_cube`), and the integral over a shrinking cube tends to zero (`tendsto_cube_zero`).
* The first time can be integrated first (`cube_cons`). If the integrand is bounded by a multiple
  of `∏ u i ^ s` with `s > -1`, then so is the integral over the first time, as a function of the
  others (`bound_cons`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology Set

variable {N : ℕ} {L : ℝ}

theorem measurableSet_cube (N : ℕ) (L : ℝ) : MeasurableSet (cube N L) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem cube_pos {x : Times N} (hx : x ∈ cube N L) (i : Fin N) : 0 < x i := (hx i (mem_univ i)).1

/-- A function on a cube is integrable if a multiple of it is a multiple of an integrable one. -/
theorem integrableOn_of_mul {F F' : Times N → ℂ} {c c' : ℂ} (hc : c ≠ 0)
    (hF : IntegrableOn F' (cube N L)) (h : ∀ x ∈ cube N L, c * F x = c' * F' x) :
    IntegrableOn F (cube N L) :=
  IntegrableOn.congr_fun (hF.const_mul (c⁻¹ * c')) (fun x hx => by
    rw [mul_assoc, ← h x hx, inv_mul_cancel_left₀ hc]) (measurableSet_cube N L)

/-- Without times the integral is the value at the only point. -/
theorem integral_cube_none (F : Times 0 → ℂ) : ∫ x in cube 0 L, F x = F 0 := by
  rw [show cube 0 L = univ from eq_univ_of_forall fun x i => i.elim0, Measure.restrict_univ,
    integral_congr_ae (.of_forall fun x => congrArg F (Subsingleton.elim x 0)), integral_const]
  simp [Measure.real, volume_pi]

/-- The integral over a box of times tends to the integral over the cube. -/
theorem tendsto_box_cube {F : Times N → ℂ} (hF : IntegrableOn F (cube N L)) :
    Tendsto (fun ε => ∫ x in timeBox N ε L, F x) (𝓝[>] 0) (𝓝 (∫ x in cube N L, F x)) :=
  tendsto_setIntegral_Icc_const hF

/-- The integral over a shrinking cube tends to zero. -/
theorem tendsto_cube_zero {F : Times (N+1) → ℂ} (hF : IntegrableOn F (cube (N+1) 1)) :
    Tendsto (fun L => ∫ x in cube (N+1) L, F x) (𝓝[>] 0) (𝓝 0) := by
  have hs {L : ℝ} (hL : L ≤ 1) : cube (N+1) L ⊆ cube (N+1) 1 :=
    fun u hu i hi => ⟨(hu i hi).1, (hu i hi).2.trans hL⟩
  have h1 : Tendsto (fun L => (volume.restrict (cube (N+1) 1)) (cube (N+1) L)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun L : ℝ => ENNReal.ofReal L ^ (N+1)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun L : ℝ => ENNReal.ofReal L ^ (N+1) :=
        (ENNReal.continuous_pow _).comp ENNReal.continuous_ofReal
      simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h2.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with L hL
    rw [Measure.restrict_apply (measurableSet_cube _ _), inter_eq_left.mpr (hs hL.2), cube,
      volume_pi_pi]
    simp
  refine (hF.tendsto_setIntegral_nhds_zero h1).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with L hL
  rw [Measure.restrict_restrict (measurableSet_cube _ _), inter_eq_left.mpr (hs hL.2)]

/-- **The first time is integrated first.** -/
theorem cube_cons {F : Times (N+1) → ℂ} (hF : IntegrableOn F (cube (N+1) L)) :
    IntegrableOn (fun x : Times N => ∫ a in Ioc 0 L, F (Fin.cons a x)) (cube N L) ∧
      ∫ x in cube (N+1) L, F x = ∫ x in cube N L, ∫ a in Ioc 0 L, F (Fin.cons a x) := by
  let φ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => ℝ) 0).symm
  have hφ (p : ℝ × (Fin N → ℝ)) : φ p = Fin.cons p.1 p.2 := Fin.insertNth_zero' _ _
  have hpre : φ ⁻¹' cube (N+1) L = Ioc (0 : ℝ) L ×ˢ cube N L := by
    ext p
    simp only [mem_preimage, hφ, mem_prod, cube, Set.mem_pi, mem_univ, true_implies]
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hmp : MeasurePreserving φ volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (N+1) => ℝ) 0).symm _
  have h1 := (hmp.integrableOn_comp_preimage φ.measurableEmbedding).mpr hF
  have h2 := hmp.setIntegral_preimage_emb φ.measurableEmbedding F (cube (N+1) L)
  rw [hpre] at h1 h2
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  simp only [Function.comp_def] at h1
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ h1] at h2
  simp only [hφ] at h1 h2
  exact ⟨h1.integral_prod_right, h2.symm⟩

/-- The integral over the first time of a function with an integrable bound. -/
theorem bound_cons (hL : 0 < L) {F : Times (N+1) → ℂ} {s C : ℝ} (hs : -1 < s)
    (hF : ∀ u ∈ cube (N+1) L, ‖F u‖ ≤ C * ∏ i, u i ^ s) :
    ∃ C' : ℝ, ∀ x ∈ cube N L, ‖∫ a in Ioc 0 L, F (Fin.cons a x)‖ ≤ C' * ∏ i, x i ^ s := by
  have hi : IntegrableOn (fun a : ℝ => a ^ s) (Ioc 0 L) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hs)
  refine ⟨C * ∫ a in Ioc 0 L, a ^ s, fun x hx => ?_⟩
  refine (norm_integral_le_of_norm_le (hi.const_mul (C * ∏ i, x i ^ s)) ?_).trans_eq ?_
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun a ha => ?_
    have h1 : (Fin.cons a x : Times (N+1)) ∈ cube (N+1) L := fun i _ => by
      refine Fin.cases ?_ (fun i => ?_) i
      exacts [ha, hx i trivial]
    refine (hF _ h1).trans_eq ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  · rw [integral_const_mul]
    ring

end HTProof.Graph.Defect
end
