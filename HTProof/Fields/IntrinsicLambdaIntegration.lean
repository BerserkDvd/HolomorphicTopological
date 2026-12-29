module

public import HTProof.Fields.DefectLambdaIntegration
public import HTProof.Universal.IntrinsicSurface

/-!
# The relation U4(b) at a vertex of a mixed graph

Layer F, for statement D8 of `SPEC.md`, section 7. `symbol` is the weight of a connected graph with
vertices in the bulk and on the defect, as a polynomial in the momenta of its vertices, for a list
`q` of holomorphic derivatives in the shifts of the edges.

* `symbol_limit`: the action of this polynomial on a test form is the limit of the boundary terms of
  the graph at small scales. `symbol_perm`: it does not depend on the order of `q`.
* `symbol_total`: the relation U4(b). The momentum of a vertex times the weight, plus the sum over
  the edges at the vertex of the weights with one more derivative in the shift of the edge, lies in
  the ideal of the total momentum along the defect. The signs are those of the ends of the edges. If
  the vertex is on the defect, the relation holds for the directions along the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
namespace Momentum
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Defect.Momentum
variable {ι κ R : Type} {n m k h t r s : ℕ}
open Filter Topology
variable (D : Finset (Fin (n+1))) (G : Graph (n+1) m) (E : Finset (Fin m))
  (hc : 0 < r+s) (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (had : E ⊆ G.edgeSet D)

/-- The weight of the connected mixed graph `G` for the derivatives `q` in the shifts of the edges,
as a polynomial in the momenta of the vertices. `D` is the set of the vertices on the defect and `E`
the set of the defect edges. -/
def symbol (t : ℕ) (q : List (Fin m × Fin (h+r))) :=
  Graph.Defect.Intrinsic.mixedPoly D G E q.get t hg hd hu had hc

/-- The weight does not depend on the order of the derivatives. -/
theorem symbol_perm {x y : List (Fin m × Fin (h+r))} (he : x.Perm y) :
    symbol D G E hc hg hd hu had t x = symbol D G E hc hg hd hu had t y :=
  Graph.Defect.Intrinsic.mixed_perm D G E hc hg hd hu had he

variable (q : List (Fin m × Fin (h+r)))

/-- The action of the weight on the test form `a` is the limit of the boundary terms at small
scales. -/
theorem symbol_limit (a : Probe (n+1) h t r s) :
    Tendsto (Graph.Defect.Intrinsic.probeFlux D G E q.get a) (𝓝[>] 0)
      (𝓝 (Graph.Defect.action a (symbol D G E hc hg hd hu had t q))) := by
  rw [symbol,← Graph.Defect.Intrinsic.local_polynomial]
  exact (Graph.Defect.Intrinsic.local_marked D G E q.get hg hd hu had hc).2 a

/-- **Integration by parts at the vertex `v`** in the direction `j`, modulo the total momentum along
the defect. If `v` is on the defect, `j` has to be a direction along the defect (`Allowed`). -/
theorem symbol_total (t : ℕ) (v : Fin (n+1)) (j : Fin (h+r)) (hv : Allowed D h r (v,j)) :
    MvPolynomial.X (v,j) * symbol D G E hc hg hd hu had t q +
      ∑ e, (G.lift.incidence e v : ℂ) • symbol D G E hc hg hd hu had t ((e,j)::q) ∈
        ideal (n+1) r (0 : Lambda.Mom h) := by
  refine action_kernel (t := t) (s := s) v _ fun a => ?_
  let b : Probe (n+1) h t r s := ⟨_,a.test.partialJet id [(v,j)]⟩
  have hb := symbol_limit D G E hc hg hd hu had q b
  have he := tendsto_finsetSum Finset.univ fun e (_ : e ∈ Finset.univ) =>
    (symbol_limit D G E hc hg hd hu had ((e,j)::q) a).const_mul (G.lift.incidence e v : ℂ)
  have hz : Graph.Defect.action b (symbol D G E hc hg hd hu had t q) +
      ∑ e, (G.lift.incidence e v : ℂ) *
        Graph.Defect.action a (symbol D G E hc hg hd hu had t ((e,j)::q)) = 0 := by
    refine tendsto_nhds_unique (hb.add he) (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun L hL => ?_))
    simp only [b,Graph.Defect.Intrinsic.probe_vertex D G E hc hg hd hu had q a v j hv hL,
      neg_mul,Finset.sum_neg_distrib,neg_add_cancel]
  have hx := action_substitute a id [(v,j)] (symbol D G E hc hg hd hu had t q)
  rw [substitute_id,show variablesOf [(v,j)] = MvPolynomial.X (v,j) by simp [variablesOf]] at hx
  simp only [map_add,map_sum,map_smul,smul_eq_mul,← hx]
  exact hz

end Momentum
end HTProof.Pairing.Defect.Intrinsic
end
