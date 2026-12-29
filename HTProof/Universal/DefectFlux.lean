module

public import HTProof.Universal.DefectDiagram

/-!
# The upper faces and the differential of the test form

Layer U, for statement U8(c), (d) of `SPEC.md`, section 7. Let `Γ` be a connected graph with a
vertex on the defect, and `a` a test form (`Diagram`). The *anomaly* of the graph at the scale `L`
is the sum of the integrals over the upper faces `{t_e = L}` minus the integral for the differential
`𝐝 a`. The signs are such that with the times in `[ε, L]` it is the sum of the integrals over the
lower faces `{t_e = ε}`, by Stokes' theorem (`DefectStokes.lean`).

The integrals over the upper faces converge absolutely (`Diagram.upper_integrable`), and so the
anomaly with the times in `[ε, L]` (`Diagram.anomalyAt`) tends for `ε → 0` to the anomaly with the
times in `(0, L]` (`Diagram.anomaly_limit`). The same holds for finite linear combinations of graphs
(`Series.anomaly_limit`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical

variable {h t r s m : ℕ}
  {E : Type} [MeasureSpace E] {F : E × Times (m+1) → ℂ}

/-- The integral of `F` over the positions on the face `{t_e = L}`, as a function of the times `t`
of the other edges, multiplied by `c`. -/
def face (c : ℂ) (F : E × Times (m+1) → ℂ) (e : Fin (m+1)) (L : ℝ) (t : Times m) :=
  c * integratePos F (Fin.insertNth (α := fun _ => ℝ) e L t)

/-- The integral over the face `{t_e = b}` of the cube `(0, L]^(m+1)` converges absolutely for
`0 < b ≤ L`. -/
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

/-- The integral over the upper face `{t_e = L}`, with the other times in `(0, L]`, converges
absolutely. -/
theorem Converges.face_integrable (hf : Converges F) (c : ℂ) (e : Fin (m+1)) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (face c F e L) (cube m L) volume :=
  hf.interior_integrable c e hL le_rfl

namespace Diagram
variable (d : Diagram h t r s)

/-- The number of the differentials of positions: `h+t` for every vertex and in addition `r+s` for
every vertex in the bulk. -/
def positionDegree := (h+t)*d.n + (r+s)*d.Dᶜ.card

/-- The differential of the time of the edge `e`, as a differential on the configurations with
vertices on the defect. -/
def dt (e : Fin (d.m+1)) : Dir d.D (d.m+1) h t r s :=
  ⟨GraphDir.time e,fun v _ _ => (GraphDir.pos_ne_time v _ e).symm⟩

/-- The sign of the face `{t_e = L}`: the top coefficient of `dt_e` times the product of all other
differentials, multiplied by the sign for moving `dt_e` past the differentials of the positions. -/
def faceSign (e : Fin (d.m+1)) :=
  (-1 : ℂ)^d.positionDegree * Grassmann.coeff Finset.univ
    (Grassmann.θ (d.dt e) * Grassmann.monomial (Finset.univ.erase (d.dt e)))

/-- The integral over the positions on the upper face `{t_e = L}`, multiplied by the sign of the
face, as a function of the times of the other edges. -/
def upperDensity (L : ℝ) (e : Fin (d.m+1)) :=
  face (d.faceSign e) (componentDensity d.D d.G h t r s d.q d.a (Finset.univ.erase e)) e L

/-- The integrand of the graph with the differential `𝐝 a` in place of the test form `a`. -/
def kinetic := integrand d.D d.G h t r s d.q (Form.d (posFrame _ _ _) d.a)

/-- The anomaly of the graph with the times in `[ε, L]`: the sum of the integrals over the upper
faces minus `(-1)^N` times the integral for `𝐝 a`, where `N` is the number `positionDegree` of the
differentials of positions. -/
def anomalyAt (ε L : ℝ) : ℂ :=
  (∑ e, ∫ x in timeBox d.m ε L, d.upperDensity L e x) -
    (-1 : ℂ)^d.positionDegree * regulated d.kinetic L ε

/-- The anomaly of the graph at the scale `L`, with the times in `(0, L]`. -/
def anomaly (L : ℝ) : ℂ :=
  (∑ e, ∫ x in cube d.m L, d.upperDensity L e x) -
    (-1 : ℂ)^d.positionDegree * value d.kinetic L

variable (hc : 0 < r+s)
include hc

/-- The integrals over the upper faces converge absolutely. -/
theorem upper_integrable {L : ℝ} (hL : 0 < L) (e : Fin (d.m+1)) :
    IntegrableOn (d.upperDensity L e) (cube d.m L) volume :=
  (component_converges d.q d.connected d.marked hc _ d.test).face_integrable _ e hL

/-- The integral of the graph for the differential of the test form converges. -/
theorem kinetic_converges : Converges d.kinetic :=
  test_converges d.q d.connected d.marked hc d.test.d

/-- **The cutoff can be removed in the anomaly** of a graph. -/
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

/-- The sum of the anomalies of the graphs in a series, with the times in `[ε, L]`. -/
def anomalyAt (ε L : ℝ) : M := eval (fun d => d.anomalyAt ε L) x
/-- The sum of the anomalies of the graphs in a series at the scale `L`. -/
def anomaly (L : ℝ) : M := eval (fun d => d.anomaly L) x

include hc in
/-- **The cutoff can be removed in the anomaly** of a finite linear combination of graphs, after any
linear map `p` to a topological vector space. -/
theorem anomaly_limit {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (x.anomalyAt ε L)) (𝓝[>] 0) (𝓝 (p (x.anomaly L))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [anomalyAt,anomaly,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.anomaly_limit hc hL).smul tendsto_const_nhds

end Series
end HTProof.Graph.Defect
end
