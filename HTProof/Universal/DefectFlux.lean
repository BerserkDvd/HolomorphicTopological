module

public import HTProof.Universal.DefectDiagram

/-!
# The mixed upper faces and the kinetic term

Section 7, towards U8(c,d) and D3. Take the limit of the signed upper
flux minus the differential of the test. The parity uses the actual
number of integration directions. Identification with insertions on
lower faces is separate.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical

variable {h t r s m : ℕ}
  {E : Type} [MeasureSpace E] {F : E × Times (m+1) → ℂ}

def face (c : ℂ) (F : E × Times (m+1) → ℂ) (e : Fin (m+1)) (L : ℝ) (t : Times m) :=
  c * integratePos F (Fin.insertNth (α := fun _ => ℝ) e L t)

theorem Converges.face_integrable (hf : Converges F) (c : ℂ) (e : Fin (m+1)) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (face c F e L) (cube m L) volume := by
  obtain ⟨C,_,hb⟩ := scaled_bound (f := integratePos F) hL (hf.bound hL)
  have hc : ∀ t ∈ posTimes (m+1), ContinuousAt (integratePos F) t := by
    have h := (hf.bound one_pos).1
    simp only [one_smul] at h
    exact h
  let ins := Fin.insertNth (α := fun _ => ℝ) e L
  have hi : Continuous ins :=
    Continuous.finInsertNth (A := fun _ => ℝ) e continuous_const continuous_id
  have he (x) (hx : x ∈ cube m L) : ins x ∈ cube (m+1) L := by
    change ∀ i, i ∈ Set.univ → ins x i ∈ Set.Ioc (0 : ℝ) L
    rw [Fin.forall_iff_succAbove e]
    refine ⟨fun _ => by simp [ins,hL],fun j _ => ?_⟩
    simp only [ins,Fin.insertNth_apply_succAbove]
    exact hx j (Set.mem_univ _)
  have hco : ContinuousOn (fun x => integratePos F (ins x)) (cube m L) :=
    fun x hx => ((hc _ (fun i => (he x hx i (Set.mem_univ _)).1)).comp
      hi.continuousAt).continuousWithinAt
  have hm : MeasurableSet (cube m L) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  unfold face
  apply Integrable.const_mul
  refine Integrable.mono' ((integrableOn_prod_rpow_Ioc m (exponent_gt m) hL.le).const_mul
    (C * L ^ exponent m)) (hco.aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  have h := hb (ins x) (he x hx)
  rw [Fin.prod_univ_succAbove _ e] at h
  simpa only [ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,mul_assoc] using h

namespace Diagram
variable (d : Diagram h t r s)

def positionDegree := (h+t)*d.n + (r+s)*d.Dᶜ.card

def dt (e : Fin (d.m+1)) : Dir d.D (d.m+1) h t r s :=
  ⟨GraphDir.time e,fun v _ _ => (GraphDir.pos_ne_time v _ e).symm⟩

/-- Evaluate the face orientation in the same basis as the graph.
Move the outward time differential past the free position slots. -/
def faceSign (e : Fin (d.m+1)) :=
  (-1 : ℂ)^d.positionDegree * Grassmann.coeff Finset.univ
    (Grassmann.θ (d.dt e) * Grassmann.monomial (Finset.univ.erase (d.dt e)))

def upperDensity (L : ℝ) (e : Fin (d.m+1)) :=
  face (d.faceSign e) (componentDensity d.D d.G h t r s d.q d.a (Finset.univ.erase e)) e L

def kinetic := integrand d.D d.G h t r s d.q (Form.d (posFrame _ _ _) d.a)

def anomalyAt (ε L : ℝ) : ℂ :=
  (∑ e, ∫ x in timeBox d.m ε L, d.upperDensity L e x) -
    (-1 : ℂ)^d.positionDegree * regulated d.kinetic L ε

def anomaly (L : ℝ) : ℂ :=
  (∑ e, ∫ x in cube d.m L, d.upperDensity L e x) -
    (-1 : ℂ)^d.positionDegree * value d.kinetic L

variable (hc : 0 < r+s)
include hc

theorem upper_integrable {L : ℝ} (hL : 0 < L) (e : Fin (d.m+1)) :
    IntegrableOn (d.upperDensity L e) (cube d.m L) volume :=
  (component_converges d.q d.connected d.marked hc _ d.test).face_integrable _ e hL

theorem kinetic_converges : Converges d.kinetic :=
  test_converges d.q d.connected d.marked hc d.test.d

theorem anomaly_limit {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => d.anomalyAt ε L) (𝓝[>] 0) (𝓝 (d.anomaly L)) :=
  (tendsto_finsetSum _ (fun e _ =>
    tendsto_setIntegral_Icc_const (d.upper_integrable hc hL e))).sub
      (((d.kinetic_converges hc).limit hL).const_mul _)

end Diagram

namespace Series
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℂ N]
  (x : Series h t r s M) (p : M →ₗ[ℂ] N) (hc : 0 < r+s)

def anomalyAt (ε L : ℝ) : M := eval (fun d => d.anomalyAt ε L) x
def anomaly (L : ℝ) : M := eval (fun d => d.anomaly L) x

include hc in
theorem anomaly_limit {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (x.anomalyAt ε L)) (𝓝[>] 0) (𝓝 (p (x.anomaly L))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [anomalyAt,anomaly,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.anomaly_limit hc hL).smul tendsto_const_nhds

end Series
end HTProof.Graph.Defect
end
