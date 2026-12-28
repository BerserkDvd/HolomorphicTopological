module

public import HTProof.Universal.DefectSurface

/-!
# Integration by parts on the upper faces

Section 7, U8(d). Insert the time differential before extracting
the top component. The same tangential integration by parts applies.
-/
@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory GraphDir Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ}

attribute [local instance] jointBorel jointHaar
variable (D : Finset (Fin n)) (G : Graph n m)
  (q : List (Fin m × Fin (h+r))) (a : TestForm n (h+r) (t+s))
  (hg : G.Connected) (hm : 0 < m) (hd : D.Nonempty) (hc : 0 < r+s)
  (ha : IsTestData a) (v : Fin n) (j : Fin (h+r)) (hv : Allowed D h r (v,j))

theorem field_edge (i : Fin m) (τ : Times m) (z : Config D h t r s) :
    field D G q.get a (time i) (z,τ) =
      G.edgeTest τ (current D m h t r s (time i)) q a (merge D h t r s z) := by
  rw [field,source,map_smul,smul_eq_mul]
  rfl

include hg ha hv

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
