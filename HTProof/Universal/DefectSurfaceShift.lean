module

public import HTProof.Universal.DefectShift
public import HTProof.Universal.DefectSurface

/-!
# Integration by parts in the integral over the upper faces

Layer U, for statements U4(b) and U8(d) of `SPEC.md` with a defect (section 7). This is the analogue
of `DefectShift.lean` for the integral `surface` of a connected graph over the upper faces of the
cube of its times. Let `j` be a holomorphic direction in which the vertex `v` can move: any
direction if `v` is in the bulk, and a direction along the defect otherwise (`Allowed`). The
integral with the derivative of the test form in the direction `j` of the position of `v` is minus
the signed sum of the integrals with one more derivative in the shift of an edge at `v`. This holds
for every component of the flux at fixed times (`flow_vertex`). So it holds for `surface`, if the
graph has an edge and a vertex on the defect and the defect is smaller than the bulk
(`surface_vertex`).
-/
@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory GraphDir Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ}

variable (D : Finset (Fin n)) (G : Graph n m)
  (q : List (Fin m × Fin (h+r))) (a : TestForm n (h+r) (t+s))
  (hg : G.Connected) (hm : 0 < m) (hd : D.Nonempty) (hc : 0 < r+s)
  (ha : IsTestData a) (v : Fin n) (j : Fin (h+r)) (hv : Allowed D h r (v,j))

/-- A component of the current of the graph is the function `edgeTest` of the positions of all
vertices, for the linear functional `current` on the forms. -/
theorem field_edge (i : Fin m) (τ : Times m) (z : Config D h t r s) :
    field D G q.get a (time i) (z,τ) =
      G.edgeTest τ (current D m h t r s (time i)) q a (merge D h t r s z) := by
  rw [field,source,map_smul,smul_eq_mul]
  rfl

include hg ha hv

/-- **U4(b) for the flux** at fixed positive times, for an allowed direction `j` of the vertex
`v`. -/
theorem flow_vertex (i : Fin m) {τ : Times m} (ht : ∀ e, 0 < τ e) :
    flow D G q.get (partialJet id [(v,j)] a) i τ =
      ∑ e, -(G.lift.incidence e v : ℂ) * flow D G ((e,j)::q).get a i τ := by
  have h₁ := (dominated D q.get hg (ha.partialJet id [(v,j)]) ht (time i)).integrable
  have h₂ (e : Fin m) (_ : e ∈ Finset.univ) :=
    (dominated D ((e,j)::q).get hg ha ht (time i)).integrable.const_mul
      (G.lift.incidence e v : ℂ)
  simp only [flow,neg_mul,Finset.sum_neg_distrib]
  simp only [← integral_const_mul]
  rw [eq_neg_iff_add_eq_zero,← integral_finsetSum _ h₂,
    ← integral_add h₁ (integrable_finsetSum _ h₂)]
  refine Eq.trans ?_ (integrated_wirt D G ht q a hg ha v j hv (current D m h t r s (time i)))
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [field_edge,(G.edgeTest_deriv τ _ q ha v j _ ht).2]

include hm hd hc in
/-- **U4(b) for the integral over the upper faces**: the integral with the derivative of the test
form in an allowed direction `j` of the position of `v` is minus the signed sum of the integrals
with one more derivative in the shift of an edge at `v`. -/
theorem surface_vertex {L : ℝ} (hL : 0 < L) :
    surface D G q.get (partialJet id [(v,j)] a) L =
      ∑ e, -(G.lift.incidence e v : ℂ) * surface D G ((e,j)::q).get a L := by
  cases m with
  | zero => omega
  | succ m =>
    let d (e) : Diagram h t r s := ⟨n,m,_,D,hd,G,hg,a,ha,((e,j)::q).get⟩
    have hi := rim_sum (m := m) Finset.univ hL (fun e => -(G.lift.incidence e v : ℂ))
      (fun i => (d i).vector) (fun i => slice_integrable (d i) hc hL)
    simp only [surface,ite_eq_left hL]
    refine Eq.trans (rim_congr hL ?_) hi
    intro e τ ht
    rw [flow_vertex D G q a hg ha v j hv e ht,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end HTProof.Graph.Defect
end
