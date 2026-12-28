module

public import HTProof.Universal.DefectCollision
public import HTProof.Analysis.BoxResidue

/-!
# Reconstructing the fixed-scale mixed anomaly from proper traces

Section 7, U8(d). Apply the box argument to the actual restricted current.
The interior and whole-graph terms are computed unconditionally. For the
remaining traces it suffices to work on compact intervals of exterior times
away from zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical
variable {m h t r s : ℕ} {E : Type} [MeasureSpace E]
  {F : E × Times (m+1) → ℂ}

theorem Converges.interior_integrable (hf : Converges F) (c : ℂ) (e : Fin (m+1)) {b L : ℝ}
    (hb : 0 < b) (hle : b ≤ L) :
    IntegrableOn (face c F e b) (cube m L) volume := by
  have hL := hb.trans_le hle
  obtain ⟨C,_,hbnd⟩ := scaled_bound (f := integratePos F) hL (hf.bound hL)
  have hc : ∀ t ∈ posTimes (m+1), ContinuousAt (integratePos F) t := by
    have h := (hf.bound one_pos).1
    simp only [one_smul] at h
    exact h
  let ins := Fin.insertNth (α := fun _ => ℝ) e b
  have hi : Continuous ins :=
    Continuous.finInsertNth (A := fun _ => ℝ) e continuous_const continuous_id
  have he (x) (hx : x ∈ cube m L) : ins x ∈ cube (m+1) L := by
    change ∀ i, i ∈ Set.univ → ins x i ∈ Set.Ioc (0 : ℝ) L
    rw [Fin.forall_iff_succAbove e]
    refine ⟨fun _ => by simp [ins,hb,hle],fun j _ => ?_⟩
    simp only [ins,Fin.insertNth_apply_succAbove]
    exact hx j (Set.mem_univ _)
  have hco : ContinuousOn (fun x => integratePos F (ins x)) (cube m L) :=
    fun x hx => ((hc _ (fun i => (he x hx i (Set.mem_univ _)).1)).comp
      hi.continuousAt).continuousWithinAt
  have hm : MeasurableSet (cube m L) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  unfold face
  apply Integrable.const_mul
  refine Integrable.mono' ((integrableOn_prod_rpow_Ioc m (exponent_gt m) hL.le).const_mul
    (C * b ^ exponent m)) (hco.aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  have h := hbnd (ins x) (he x hx)
  rw [Fin.prod_univ_succAbove _ e] at h
  simpa only [ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,mul_assoc] using h

namespace Diagram
open BoxTrace
variable (d : Diagram h t r s) (hc : 0 < r+s) {L : ℝ}

def faces (e : Fin (d.m+1)) (b : ℝ) := d.upperDensity b e

def divergence (u : Times (d.m+1)) := (-1 : ℂ)^d.positionDegree * integratePos d.kinetic u

theorem total_box (hL : 0 < L) :
    defect d.faces d.divergence 0 (fun _ => L) = d.anomaly L := by
  simp only [defect,side,Pi.zero_apply,hL,↓reduceIte,lt_self_iff_false,sub_zero,
    Function.comp_def,faces,region,anomaly,divergence,integral_const_mul,value,Defect.cube]

include hc

theorem face_integrable : FaceIntegrable L d.faces := fun e _ hb hle =>
  (component_converges d.q d.connected d.marked hc _ d.test).interior_integrable
    (d.faceSign e) e hb hle

theorem div_integrable (hL : 0 < L) : IntegrableOn d.divergence (BoxTrace.cube _ L) :=
  ((d.kinetic_converges hc).absolute hL).const_mul _

theorem interior_zero (a b : Times (d.m+1)) (h : Valid L a b) (hz : zeros a = ∅) :
    defect d.faces d.divergence a b = 0 := by
  have hp (i : Fin (d.m+1)) : 0 < a i := (h i).1.lt_of_ne fun hi => by
    have := (mem_zeros i).mpr hi.symm
    simp [hz] at this
  have he (i) := (hp i).trans (h i).2.1
  have hin (u) (hu : u ∈ Set.Icc a b) : u ∈ posTimes (d.m+1) := fun i => (hp i).trans_le (hu.1 i)
  have hd (i) (u) (hu : u ∈ Set.Icc a b) := (d.vector_diff i (hin u hu)).hasFDerivAt
  have hg : ContinuousOn d.divergence (Set.Icc a b) := by
    have hh := ((d.kinetic_converges hc).bound one_pos).1
    simp only [one_smul] at hh
    exact continuousOn_const.mul fun u hu => (hh u (hin u hu)).continuousWithinAt
  have hdiv : Set.EqOn (fun u => ∑ i, fderiv ℝ (d.vector i) u (Pi.single i 1))
      d.divergence (Set.Icc a b) := fun u hu => d.vector_div (hin u hu)
  have hi := (hg.integrableOn_Icc (μ := volume)).congr_fun hdiv.symm measurableSet_Icc
  have hh := integral_divergence_of_hasFDerivAt_off_countable' a b (fun i => (h i).2.1.le)
    d.vector (fun i u => fderiv ℝ (d.vector i) u) ∅ Set.countable_empty
    (fun i u hu => (hd i u hu).continuousAt.continuousWithinAt)
    (fun u hu i => hd i u ⟨fun j => (hu.1 j (Set.mem_univ _)).1.le,
      fun j => (hu.1 j (Set.mem_univ _)).2.le⟩) hi
  rw [setIntegral_congr_fun measurableSet_Icc hdiv] at hh
  simp only [defect,side,hp,he,↓reduceIte,integral_region_eq,sub_eq_zero]
  refine Eq.trans ?_ hh.symm
  refine Finset.sum_congr rfl fun e _ => ?_
  have hf (c : ℝ) (hc' : 0 < c) :
      (∫ x in Set.Icc (a ∘ e.succAbove) (b ∘ e.succAbove), d.faces e c x) =
      ∫ x in Set.Icc (a ∘ e.succAbove) (b ∘ e.succAbove),
        d.vector e (Fin.insertNth (α := fun _ => ℝ) e c x) :=
    setIntegral_congr_fun measurableSet_Icc fun _ hx => (d.vector_eq e
      (insertNth_pos e hc' fun j => (hp _).trans_le (hx.1 j))).symm
  exact congrArg₂ (· - ·) (hf _ (he e)) (hf _ (hp e))

omit hc in
theorem top_mass (z : ℂ) (y : Times (m+1)) :
    mass Finset.univ (fun _ => z) 0 y = z := by
  have hz : zeros (0 : Times (m+1)) = Finset.univ := by ext; simp
  have : IsEmpty (↥((Finset.univ : Finset (Fin (m+1)))ᶜ)) :=
    ⟨fun i => Finset.mem_compl.mp i.prop (Finset.mem_univ _)⟩
  simp [mass,hz,region,Measure.real,volume_pi_pi]

theorem anomaly_of_traces (hL : 0 < L)
    (f : ∀ S : Finset (Fin (d.m+1)), Density S)
    (hf : ∀ S, IntegrableOn (f S) (BoxTrace.cube _ L)) (h0 : f ∅ = 0)
    (htrace : ∀ x y, Valid L x y → (zeros x).Nonempty → zeros x ≠ Finset.univ →
      Tendsto (inner d.faces x y) (𝓝[>] 0) (𝓝 (mass (zeros x) (f (zeros x)) x y))) :
    d.anomaly L = d.collision +
      ∑ S ∈ Finset.univ.erase Finset.univ, ∫ t in BoxTrace.cube (↥(Sᶜ)) L, f S t := by
  let R : ∀ S : Finset (Fin (d.m+1)), Density S :=
    fun S => if S = Finset.univ then fun _ => d.collision else f S
  have hR (S) : IntegrableOn (R S) (BoxTrace.cube _ L) := by
    unfold R
    split
    · refine integrableOn_const ?_
      unfold BoxTrace.cube region
      rw [volume_pi_pi]
      exact ENNReal.prod_ne_top fun _ _ => measure_Ioc_lt_top.ne
    · exact hf S
  have hR0 : R ∅ = 0 := by
    have hn : (∅ : Finset (Fin (d.m+1))) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
    simp [R,h0,hn]
  have hF := d.face_integrable hc (L := L)
  have hg := d.div_integrable hc hL
  rw [← d.total_box hL]
  have h : Valid L (0 : Times (d.m+1)) (fun _ => L) := fun _ => ⟨le_rfl,hL,le_rfl⟩
  refine (eq_total hR (defect_splits hF hg) (d.interior_zero hc) hR0 ?_ h).trans ?_
  · intro x y hv hs
    by_cases he : zeros x = Finset.univ
    · have hx : x = 0 := funext fun i => (mem_zeros i).mp (he ▸ Finset.mem_univ _)
      rw [he,hx,show R Finset.univ = (fun _ => d.collision) by simp [R],top_mass]
      refine (d.collapse hc).congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
      dsimp only
      rw [show shrink 0 y a = fun _ => a from funext fun i => by simp [shrink]]
      exact (d.total_box ha).symm
    · simp only [R,ite_eq_right he]
      exact tendsto_defect hF hg hv hs (htrace x y hv hs he)
  · unfold total
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ),
      show R Finset.univ = (fun _ => d.collision) by simp [R],top_mass]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    have hz : zeros (0 : Times (d.m+1)) = Finset.univ := by ext; simp
    simp [R,(Finset.mem_erase.mp hS).1,mass,hz,BoxTrace.cube]
    rfl

end Diagram
end HTProof.Graph.Defect
end
