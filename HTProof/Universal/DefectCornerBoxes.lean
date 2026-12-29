module

public import HTProof.Universal.DefectCornerBound

/-!
# Integrability and Stokes' theorem on boxes with one fixed time

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). The fluxes of a `Corner` and their
divergence, as functions of all times with `t_ω` replaced by `L`, are bounded by products of powers
of the times with exponents larger than `-1` (`frozen_bound`). So the divergence is integrable over
the cube `(0, L]^(m+1)` (`div_integrable`), and the fluxes are integrable over the faces away from
zero (`face_integrable`). On a box of times away from zero the flux through the faces is the
integral of the divergence (`interior_zero`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Corner
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {h t r s : ℕ} (d : Corner h t r s) (hc : 0 < r+s)
  {x y : Times (d.m+1)} {S : Finset (Fin (d.m+1))} {e : Fin (d.m+1)}

/-- The integral of `F` over the positions at the times `freeze u` is bounded by a product of powers
of the times `u`, with exponents larger than `-1`. -/
theorem frozen_bound {E : Type} [MeasureSpace E] {F : E × Times (d.m+1) → ℂ}
    (hf : Converges F) {f : Times (d.m+1) → ℂ} (c : ℂ)
    (he : ∀ u ∈ posTimes (d.m+1), f u = c * integratePos F (d.freeze u)) :
    ∃ C : ℝ, ∀ u ∈ cube (d.m+1) d.L, ‖f u‖ ≤ C * ∏ i, u i ^ exponent d.m := by
  obtain ⟨C,hC,hb⟩ := scaled_bound (f := integratePos F) d.pos (hf.bound d.pos)
  refine ⟨‖c‖ * C,fun u hu => ?_⟩
  have hp : ∀ i, 0 < u i := fun i => (hu i (Set.mem_univ _)).1
  have ht := fun i => (hu i (Set.mem_univ _)).2
  rw [he u hp,norm_mul,mul_assoc]
  have hρ : exponent d.m ≤ 0 := by
    unfold exponent
    have h : (1:ℝ) / (2 * (d.m + 1 : ℝ)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) d.m]
    linarith
  refine mul_le_mul_of_nonneg_left ((hb (d.freeze u) (fun i _ =>
    ⟨d.freeze_pos hp i,d.freeze_le ht i⟩)).trans (mul_le_mul_of_nonneg_left ?_ hC)) (norm_nonneg _)
  exact Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (d.freeze_pos hp i).le _)
    fun i _ => Real.rpow_le_rpow_of_nonpos (hp i) (d.le_freeze ht i) hρ

include hc

/-- The divergence is integrable over the cube `(0, L]^(m+1)`. -/
theorem div_integrable : IntegrableOn d.divergence (BoxTrace.cube _ d.L) := by
  obtain ⟨C,hb⟩ := d.frozen_bound
    (component_converges d.q d.connected d.marked hc _ d.test.d)
    (f := d.divergence) (d.kineticDiagram.faceSign d.ω)
    (fun u hu => d.kineticDiagram.vector_eq d.ω (d.freeze_pos hu))
  have hm : MeasurableSet (cube (d.m+1) d.L) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hco : ContinuousOn d.divergence (cube (d.m+1) d.L) := fun u hu =>
    (d.divergence_diff fun i => (hu i (Set.mem_univ _)).1).continuousAt.continuousWithinAt
  refine Integrable.mono' ((integrableOn_prod_rpow_Ioc (d.m+1) (exponent_gt d.m)
    d.pos.le).const_mul C) (hco.aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with u hu using hb u hu

/-- The fluxes are integrable over the faces away from zero. -/
theorem face_integrable : FaceIntegrable d.L d.faces := by
  intro e b hb hle
  by_cases he : e = d.ω
  · subst e
    simp [faces,frozen,comp_def,d.vector_self]
  obtain ⟨C,hbnd⟩ := d.frozen_bound
    (component_converges d.q d.connected d.marked hc (d.indices e) d.test)
    (f := d.frozen e) (d.sign e) (fun u hu => d.vector_eq e he (d.freeze_pos hu))
  let ins := Fin.insertNth (α := fun _ => ℝ) e b
  have hi (x) (hx : x ∈ cube d.m d.L) : ins x ∈ cube (d.m+1) d.L := by
    change ∀ i, i ∈ Set.univ → ins x i ∈ Set.Ioc (0 : ℝ) d.L
    rw [Fin.forall_iff_succAbove e]
    refine ⟨fun _ => by simp [ins,hb,hle],fun j _ => ?_⟩
    simp only [ins,Fin.insertNth_apply_succAbove]
    exact hx j (Set.mem_univ _)
  have hm : MeasurableSet (cube d.m d.L) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  refine Integrable.mono' ((integrableOn_prod_rpow_Ioc d.m (exponent_gt d.m) d.pos.le).const_mul
    (C * b ^ exponent d.m)) ((d.faces_continuous e b hb hle).aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  have h := hbnd (ins x) (hi x hx)
  rw [Fin.prod_univ_succAbove _ e] at h
  simpa only [ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,mul_assoc] using! h

omit hc in
/-- **Stokes' theorem on a box of times away from zero**: the flux through the faces is the integral
of the divergence. -/
theorem interior_zero (a b : Times (d.m+1)) (h : Valid d.L a b) (hz : zeros a = ∅) :
    defect d.faces d.divergence a b = 0 := by
  have hp (i : Fin (d.m+1)) : 0 < a i := (h i).1.lt_of_ne fun hi => by
    have := (mem_zeros i).mpr hi.symm
    simp [hz] at this
  have he (i) := (hp i).trans (h i).2.1
  have hin (u) (hu : u ∈ Set.Icc a b) : u ∈ posTimes (d.m+1) := fun i => (hp i).trans_le (hu.1 i)
  have hd (i) (u) (hu : u ∈ Set.Icc a b) := (d.frozen_diff (hin u hu) i).hasFDerivAt
  have hg : ContinuousOn d.divergence (Set.Icc a b) := by
    exact fun u hu => (d.divergence_diff (hin u hu)).continuousAt.continuousWithinAt
  have hdiv : Set.EqOn (fun u => ∑ i, fderiv ℝ (d.frozen i) u (Pi.single i 1))
      d.divergence (Set.Icc a b) := fun u hu => d.frozen_div (hin u hu)
  have hi := (hg.integrableOn_Icc (μ := volume)).congr_fun hdiv.symm measurableSet_Icc
  have hh := integral_divergence_of_hasFDerivAt_off_countable' a b (fun i => (h i).2.1.le)
    d.frozen (fun i u => fderiv ℝ (d.frozen i) u) ∅ Set.countable_empty
    (fun i u hu => (hd i u hu).continuousAt.continuousWithinAt)
    (fun u hu i => hd i u ⟨fun j => (hu.1 j (Set.mem_univ _)).1.le,
      fun j => (hu.1 j (Set.mem_univ _)).2.le⟩) hi
  rw [setIntegral_congr_fun measurableSet_Icc hdiv] at hh
  simp only [defect,side,hp,he,↓reduceIte,integral_region_eq,sub_eq_zero]
  refine Eq.trans ?_ hh.symm
  refine Finset.sum_congr rfl fun e _ => ?_
  rfl

end HTProof.Graph.Defect.Corner
end
