module

public import HTProof.Fields.IntrinsicPermutationForms
public import HTProof.Fields.IntrinsicPermutationWick

/-!
# Transport of the ambient kernel with its time determinant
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


theorem blocks_at :
    (blocks B E h t r s).prod p = (List.ofFn (wedgeAt B E p)).prod := by
  rw [blocks,List.prod_flatten,List.map_ofFn,Pi.list_prod_apply,List.map_ofFn]
  rfl

def orientedChange (E J' : Finset (Fin m)) (e : Equiv.Perm (Fin m)) (h t r s : ℕ) :=
  wickPhase J' h t r s * (suspendedOrder E e h t r s * permSign e 1)

include he hp in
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