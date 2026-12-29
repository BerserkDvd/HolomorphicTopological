module

public import HTProof.Fields.DefectLambdaPack

/-!
# Integration by parts at a vertex for the momentum polynomial of a graph

Layer F, for statement U4(b) of `SPEC.md`, for the graphs of section 7. The momentum polynomial of a
connected graph with a vertex on the defect satisfies the identity of U4(b): the momentum of a
vertex `v` plus the derivatives in the shifts of the edges at `v`, with signs, acts by zero. For a
vertex in the bulk this holds in all holomorphic directions, and for a vertex on the defect in the
directions along the defect. It holds modulo the total momenta along the defect (`symbol_total`).

The proof uses that the action of the polynomial on a test form is the limit for `L → 0` of the sum
over the upper faces of the graph (`symbol_limit`), for which the identity is integration by parts.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

open Filter Topology
variable (D : Finset (Fin n)) (A : Graph n m) (hc : 0 < r+s)
  (hd : D.Nonempty) (hg : A.Connected) (hm : 0 < m)
  (q : List (Fin m × Fin (h+r)))

include hd hg hm in
/-- **The action of the momentum polynomial on a test form** is the limit for `L → 0` of the sum
over the upper faces of the graph, up to the normalization of the volume of the defect. -/
theorem symbol_limit (a : Probe n h t r s) :
    Tendsto (fun L => (vertexFactor h)⁻¹ * surface D A q.get a.a L) (𝓝[>] (0 : ℝ))
      (𝓝 (Graph.Defect.action a (Marked.symbol D A t hc q))) := by
  cases m with
  | zero => omega
  | succ m =>
    let d : Diagram h t r s := ⟨n,m,q.length,D,hd,A,hg,a.a,a.test,q.get⟩
    rw [Marked.symbol,dite_eq_left hg,dite_eq_left hd,map_smul,smul_eq_mul,
      ← local_polynomial D A _ hg hd hc a]
    rw [show localValue D A q.get a = d.collision from d.localValue_eq hc a]
    exact (surface_limit d hc).const_mul _

/-- If there is one letter at each vertex, the momentum of a vertex is the momentum of its
letter. -/
theorem substitute_id (P : Jets (Fin n) h) : substitute id h P = P := by
  have he : substitute (id : Fin n → Fin n) h = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [substitute,jetAt]
  rw [he]
  rfl

include hd hg hm in
/-- **Integration by parts at the vertex `v`** in the direction `j`: the momentum of `v` times the
momentum polynomial of the graph, plus the momentum polynomials with one more derivative in the
shift of an edge at `v`, with signs, is in the ideal of the total momenta along the defect. For a
vertex `v` on the defect the direction `j` has to be along the defect. -/
theorem symbol_total (t : ℕ) (v : Fin n) (j : Fin (h+r)) (hv : Allowed D h r (v,j)) :
    MvPolynomial.X (v,j) * Marked.symbol D A t hc q +
      ∑ e, (A.lift.incidence e v : ℂ) • Marked.symbol D A t hc ((e,j)::q) ∈
        ideal n r (0 : Lambda.Mom h) := by
  refine action_kernel (t := t) (s := s) v _ fun a => ?_
  let b : Probe n h t r s := ⟨_,a.test.partialJet id [(v,j)]⟩
  have hb := symbol_limit D A hc hd hg hm q b
  have he := tendsto_finsetSum Finset.univ fun e (_ : e ∈ Finset.univ) =>
    (symbol_limit D A hc hd hg hm ((e,j)::q) a).const_mul (A.lift.incidence e v : ℂ)
  have hz : Graph.Defect.action b (Marked.symbol D A t hc q) +
      ∑ e, (A.lift.incidence e v : ℂ) *
        Graph.Defect.action a (Marked.symbol D A t hc ((e,j)::q)) = 0 := by
    refine tendsto_nhds_unique (hb.add he) (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun L hL => ?_))
    simp only [b,surface_vertex D A q a.a hg hm hd hc a.test v j hv hL,
      neg_mul,Finset.sum_neg_distrib,mul_neg,Finset.mul_sum]
    rw [eq_comm,neg_add_eq_zero]
    exact Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _
  have hx := action_substitute a id [(v,j)] (Marked.symbol D A t hc q)
  rw [substitute_id,show variablesOf [(v,j)] = MvPolynomial.X (v,j) by simp [variablesOf]] at hx
  simp only [map_add,map_sum,map_smul,smul_eq_mul,← hx]
  exact hz

end HTProof.Pairing.Defect.Momentum
end
