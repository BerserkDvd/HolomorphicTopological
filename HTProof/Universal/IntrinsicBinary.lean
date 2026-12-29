module

public import HTProof.Universal.IntrinsicCollision
public import HTProof.Universal.DefectAllCuts

/-!
# Graphs without defect edges

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). A graph with an empty set `E`
of defect edges is a graph in the sense of `DefectDiagram.lean` (`forget`). Its anomaly and the
contribution of the whole graph are the same in both descriptions (`anomaly_empty`,
`collision_empty`). So statement U8(d) for it is the one of `DefectAllCuts.lean`, and it holds also
if the defect has dimension zero (`cuts_empty`).

If the product of the propagators of a graph vanishes identically, its integrals and its anomaly are
zero (`value_zero`, `anomaly_zero`). This holds with and without defect edges.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
namespace Diagram
variable {h t r s : ℕ} (d : Diagram h t r s)

/-- The graph without its set of defect edges. -/
def forget : Defect.Diagram h t r s :=
  ⟨d.n,d.m,d.k,d.D,d.marked,d.G,d.connected,d.a,d.test,d.q⟩

/-- Without defect edges the density of the integral is the function `componentDensity` of
`DefectTest.lean`. -/
theorem density_empty (he : d.E = ∅) (a : TestForm d.n (h+r) (t+s))
    (K : Finset (Fin (d.m+1))) :
    Intrinsic.density d.D d.G d.E h t r s d.q a K =
      componentDensity d.D d.G h t r s d.q a K := by
  funext z
  rw [Intrinsic.density,he,no_intrinsic,componentDensity]

/-- Without defect edges the anomaly is the one of the graph `forget`. -/
theorem anomaly_empty (he : d.E = ∅) : d.anomaly = d.forget.anomaly := by
  have hk : d.kinetic = d.forget.kinetic := by
    rw [kinetic,d.density_empty he]
    funext z
    rw [componentDensity,output_top]
    rfl
  funext L
  simp only [anomaly,upperDensity,d.density_empty he,hk]
  rfl

/-- Without defect edges the contribution of the whole graph is the one of the graph `forget`. -/
theorem collision_empty (he : d.E = ∅) : d.collision = d.forget.collision := by
  rw [collision,d.anomaly_empty he]
  rfl

/-- **U8(d) for a graph without defect edges**: the anomaly is the contribution of the whole graph
plus the sum over the proper subsets of the vertices. The defect can have dimension zero. -/
theorem cuts_empty (hc : 0 < r+s) (he : d.E = ∅) {L : ℝ} (hL : 0 < L) :
    d.anomaly L = d.collision + allCuts d.D d.G h t r s hc d.q d.a L := by
  rw [d.collision_empty he,d.anomaly_empty he]
  exact d.forget.anomaly_allCuts hc hL

/-- The integral of the graph is zero for every test form if the product of the propagators vanishes
identically. -/
theorem value_zero (hv : ¬ d.Survives) (a : TestForm d.n (h+r) (t+s)) (L : ℝ) :
    value (Intrinsic.density d.D d.G d.E h t r s d.q a Finset.univ) L = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
  have hz (z : JointSpace d.n d.Dᶜ.card h t r s) :
      product d.D d.G d.E h t r s 0 (ambient d.D (z, u)) = 0 := by_contra fun hn =>
    hv ⟨_, on_ambient d.D (z, u), fun i => (hu i (Set.mem_univ _)).1, 0, hn⟩
  simp only [integratePos, Intrinsic.density, hz, mul_zero, map_zero, integral_zero]

/-- The anomaly is zero if the product of the propagators vanishes identically. -/
theorem anomaly_zero (hv : ¬ d.Survives) {L : ℝ} (hL : 0 < L) : d.anomaly L = 0 := by
  have hk : value d.kinetic L = 0 := d.value_zero hv _ L
  change (∑ e, d.upper e L) - _ = _
  simp only [d.upper_zero hv _ hL,Finset.sum_const_zero,hk,mul_zero,sub_zero]

end Diagram
end HTProof.Graph.Defect.Intrinsic
end
