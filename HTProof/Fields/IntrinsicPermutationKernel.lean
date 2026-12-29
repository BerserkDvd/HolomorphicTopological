module

public import HTProof.Fields.IntrinsicPermutationForms
public import HTProof.Fields.IntrinsicPermutationPhase
public import HTProof.Fields.IntrinsicPermutationWick

/-!
# The product of the forms of all edges under a permutation of the edges

Layer F, for statement D8 of `SPEC.md`, section 7. The integrand of a graph contains the product of
the forms of all edges and a scalar factor. Let the edges be renumbered by `e`.

* `blocks_move`: the product of the forms, with the sign `wickPhase`, is obtained from that of the
  original graph by the renumbering of the times and of their differentials, up to the sign
  `suspendedOrder` and the sign of `e`.
* `weight_move`: the scalar factor, that is, the product of the exponential functions of the edges
  with their normalizations, only changes by the renumbering of the times.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Graph Graph.Defect Graph.Defect.Intrinsic Koszul
set_option maxHeartbeats 1000000
variable {n m k h t r s : ℕ}

variable (D : Finset (Fin n)) (B : Graph n m) (E J' : Finset (Fin m)) (e : Equiv.Perm (Fin m))
  (he : ∀ i, e i ∈ J' ↔ i ∈ E) (p : X n m h t r s) (hp : ∀ i, 0 < p.2 i)


/-- The product of the forms of all edges at a point. -/
theorem blocks_at :
    (blocks B E h t r s).prod p = (List.ofFn (wedgeAt B E p)).prod := by
  rw [blocks,List.prod_flatten,List.map_ofFn,Pi.list_prod_apply,List.map_ofFn]
  rfl

/-- The sign `wickPhase` of the renumbered graph times two signs of the renumbering `e`: the sign
`suspendedOrder` for the propagators and the sign of `e` for the times. `J'` is the set of the
defect edges after the renumbering. -/
def orientedChange (E J' : Finset (Fin m)) (e : Equiv.Perm (Fin m)) (h t r s : ℕ) :=
  wickPhase J' h t r s * (suspendedOrder E e h t r s * permSign e 1)

include he hp in
/-- **The product of the forms of all edges after a renumbering of the edges**, up to the signs
`orientedChange` and `wickPhase`. -/
theorem blocks_move :
    orientedChange E J' e h t r s • (blocks (B.permEdges e.symm) J' h t r s).prod p =
    wickPhase E h t r s • Grassmann.relabel (permDir e.symm)
      ((blocks B E h t r s).prod (permTimes e.symm p)) := by
  have hh : ∀ i, 0 < (permTimes e.symm p).2 i := fun i => hp _
  have hj : Graph.Defect.Intrinsic.edgeDegree J' h t r s = Graph.Defect.Intrinsic.edgeDegree E h t r s ∘ e.symm := by
    funext i
    have hi : i ∈ J' ↔ e.symm i ∈ E := by simpa using he (e.symm i)
    simp [Graph.Defect.Intrinsic.edgeDegree,hi]
  have H := congrArg (Grassmann.relabel (permDir e.symm))
    (twist_move _ e _ (wedge_swap B E (permTimes e.symm p) hh))
  rw [map_smul,map_smul,map_list_prod,List.map_ofFn] at H
  rw [blocks_at,blocks_at,orientedChange,suspendedOrder,wickPhase,degrees,hj,
    show wedgeAt (B.permEdges e.symm) J' p = Grassmann.relabel (permDir e.symm) ∘
      (wedgeAt B E (permTimes e.symm p) ∘ e.symm) from funext (wedge_move B E J' e he p hp)]
  exact H

include he in
/-- The scalar factor of the integrand after a renumbering of the edges. -/
theorem weight_move :
    Graph.Defect.Intrinsic.weight (B.permEdges e.symm) J' p =
    Graph.Defect.Intrinsic.weight B E (permTimes e.symm p) := by
  rw [Graph.Defect.Intrinsic.weight,Graph.Defect.Intrinsic.weight,
    show (B.permEdges e.symm).lift = B.lift.permEdges e.symm from rfl,
    anchoredWeight,anchoredWeight]
  congr 1
  · exact Fintype.prod_equiv e.symm _ _ fun i => by
      have hi : i ∈ J' ↔ e.symm i ∈ E := by simpa using he (e.symm i)
      simp [Graph.Defect.Intrinsic.adjust,hi]
  · refine congrArg₂ (· * ·) rfl ?_
    refine Fintype.prod_equiv e.symm _ _ fun i => ?_
    rw [Graph.permEdges_anchoredEdgeMap]
    rfl

end HTProof.Pairing.Defect.Intrinsic.Momentum
end