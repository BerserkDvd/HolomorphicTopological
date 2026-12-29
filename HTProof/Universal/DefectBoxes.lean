module

public import HTProof.Universal.DefectCollision
public import HTProof.Analysis.BoxResidue

/-!
# The anomaly from the limits at the lower faces

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The integrals over the
positions define a flux on the space of times, with one component for every edge
(`DefectStokes.lean`). Its divergence is the integral for the differential of the test form. For a
box of times consider the flux through its faces away from zero minus the integral of the
divergence. This function of the box (`BoxTrace.defect`) is additive when a box is divided into two.
It is zero for a box away from zero, by Stokes' theorem (`Diagram.interior_zero`), and for the cube
`(0, L]^(m+1)` it is the anomaly (`Diagram.total_box`). An additive function of boxes which is zero
for all boxes away from zero is determined by its limits when those sides of a box which touch zero
shrink together (`BoxTrace.lean`).

So the anomaly is known if the limits at the lower faces are known (`Diagram.anomaly_of_traces`).
Suppose that for every nonempty proper set `S` of edges, whose times tend to zero together, the
integrals over the lower faces tend to the integral of an integrable function `f S` of the other
times. Then the anomaly at the scale `L` is its limit for small scales, `Diagram.collision`, plus
the sum of the integrals of the `f S` over `(0, L]`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical
variable {m h t r s : ℕ} {E : Type} [MeasureSpace E]
  {F : E × Times (m+1) → ℂ}

namespace Diagram
open BoxTrace
variable (d : Diagram h t r s) (hc : 0 < r+s) {L : ℝ}

/-- The flux through the face `{t_e = b}`, with the sign of the face, as a function of the times of
the other edges. This is `upperDensity` at the scale `b`. -/
def faces (e : Fin (d.m+1)) (b : ℝ) := d.upperDensity b e

/-- The divergence of the flux: the integral over the positions for the differential of the test
form, with the sign `(-1)^N` for the number `N` of the differentials of positions. -/
def divergence (u : Times (d.m+1)) := (-1 : ℂ)^d.positionDegree * integratePos d.kinetic u

/-- The anomaly is the flux through the upper faces of the cube minus the integral of the
divergence. -/
theorem total_box (hL : 0 < L) :
    defect d.faces d.divergence 0 (fun _ => L) = d.anomaly L := by
  simp only [defect,side,Pi.zero_apply,hL,↓reduceIte,lt_self_iff_false,sub_zero,
    Function.comp_def,faces,region,anomaly,divergence,integral_const_mul,value,Defect.cube]

include hc

/-- The integrands on the faces away from zero are integrable. -/
theorem face_integrable : FaceIntegrable L d.faces := fun e _ hb hle =>
  (component_converges d.q d.connected d.marked hc _ d.test).interior_integrable
    (d.faceSign e) e hb hle

/-- The divergence is integrable over the cube `(0, L]^(m+1)`. -/
theorem div_integrable (hL : 0 < L) : IntegrableOn d.divergence (BoxTrace.cube _ L) :=
  ((d.kinetic_converges hc).absolute hL).const_mul _

/-- **Stokes' theorem on a box of times away from zero**: the flux through the faces is the integral
of the divergence. -/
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
/-- For the set of all edges the integral over the other times is the value itself, since no times
are left. -/
theorem top_mass (z : ℂ) (y : Times (m+1)) :
    mass Finset.univ (fun _ => z) 0 y = z := by
  have hz : zeros (0 : Times (m+1)) = Finset.univ := by ext; simp
  have : IsEmpty (↥((Finset.univ : Finset (Fin (m+1)))ᶜ)) :=
    ⟨fun i => Finset.mem_compl.mp i.prop (Finset.mem_univ _)⟩
  simp [mass,hz,region,Measure.real,volume_pi_pi]

/-- **The anomaly from the limits at the lower faces.** If for every nonempty proper set `S` of
edges the integrals over the faces where the times of `S` tend to zero converge to integrals of
`f S`, the anomaly is `collision` plus the sum of the integrals of all `f S`. -/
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
