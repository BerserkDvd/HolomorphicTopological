module

public import HTProof.Universal.DefectCornerSum

/-!
# Removing the spare time coordinate

Section 7, U7. Changing variables to the marked time and its complement
contributes exactly one factor of the upper cutoff.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {m : ℕ} (F : Fin (m+1) → Times (m+1) → ℂ) {L : ℝ} (i : Fin (m+1))

theorem integral_freeze (hL : 0 < L) :
    (∫ t in cube (m+1) L, F i (update t i L)) =
      (L : ℂ) * ∫ v in cube m L, slice F L i v := by
  let φ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  have hφ (p : ℝ × (Fin m → ℝ)) : φ p = i.insertNth p.1 p.2 := rfl
  have hpre : φ ⁻¹' cube (m + 1) L = Set.Ioc (0 : ℝ) L ×ˢ cube m L := by
    ext p
    simp only [Set.mem_preimage, hφ, Set.mem_prod, cube, Set.mem_pi, Set.mem_univ, true_implies]
    rw [Fin.forall_iff_succAbove i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hmp : MeasurePreserving φ volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm _
  rw [← hmp.setIntegral_preimage_emb φ.measurableEmbedding (fun t => F i (update t i L))
    (cube (m + 1) L), hpre]
  have h := integral_fun_snd (μ := volume.restrict (Set.Ioc (0 : ℝ) L))
    (ν := volume.restrict (cube m L)) (fun v => slice F L i v)
  rw [Measure.prod_restrict] at h
  simpa only [Function.comp_def, hφ, Fin.update_insertNth, slice, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hL.le, Complex.real_smul] using! h

theorem integrable_freeze (hf : IntegrableOn (slice F L i) (cube m L)) :
    IntegrableOn (fun t => F i (update t i L)) (cube (m+1) L) := by
  let φ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  have hφ (p : ℝ × (Fin m → ℝ)) : φ p = i.insertNth p.1 p.2 := rfl
  have hpre : φ ⁻¹' cube (m + 1) L = Set.Ioc (0 : ℝ) L ×ˢ cube m L := by
    ext p
    simp only [Set.mem_preimage, hφ, Set.mem_prod, cube, Set.mem_pi, Set.mem_univ, true_implies]
    rw [Fin.forall_iff_succAbove i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hmp : MeasurePreserving φ volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm _
  rw [← hmp.integrableOn_comp_preimage φ.measurableEmbedding,hpre,IntegrableOn]
  change Integrable _ (((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))).restrict
    (Set.Ioc (0 : ℝ) L ×ˢ cube m L))
  rw [← Measure.prod_restrict]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  simpa only [Function.comp_def,hφ,Fin.update_insertNth,slice] using!
    (show Integrable (slice F L i) (volume.restrict (cube m L)) from hf).comp_snd (volume.restrict (Set.Ioc (0 : ℝ) L))

theorem sum_freeze (hL : 0 < L) :
    (∑ j, ∫ t in cube (m+1) L, F j (update t j L)) = (L : ℂ) * rimFlux F L := by
  simp only [integral_freeze _ _ hL,rim_eq _ hL,Finset.mul_sum]

end HTProof.Graph.Defect
end
