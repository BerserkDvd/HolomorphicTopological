module

public import HTProof.Fields.IntrinsicPermutationPhase
public import HTProof.Universal.DefectSurfaceEdges

/-!
# Renaming time variables in the two-colour form

The ambient graph frame is used for both kinds of edge. On an
intrinsic edge, the spacetime map is postcomposed with the tangent
projection before taking its differential forms.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Graph Graph.Defect Graph.Defect.Intrinsic Koszul
set_option maxHeartbeats 360000
variable {n m k h t r s : ℕ}

open Grassmann
variable (B : Graph n m) (E J' : Finset (Fin m)) (e : Equiv.Perm (Fin m))
  (he : ∀ i, e i ∈ J' ↔ i ∈ E) (p : X n m h t r s) (hp : ∀ i, 0 < p.2 i)

def wedgeAt (i : Fin m) := (Graph.Defect.Intrinsic.block B E h t r s i).prod p

include hp in
theorem wedge_swap (i j : Fin m) :
    wedgeAt B E p i * wedgeAt B E p j =
      (-1 : ℂ)^(Graph.Defect.Intrinsic.edgeDegree E h t r s i * Graph.Defect.Intrinsic.edgeDegree E h t r s j) •
        (wedgeAt B E p j * wedgeAt B E p i) := by
  have hw (a : Fin m) : ∃ v : List (J n m h t r s → ℂ),
      v.length = Graph.Defect.Intrinsic.edgeDegree E h t r s a ∧ wedgeAt B E p a =
        (v.map (ExteriorAlgebra.ι ℂ)).prod := by
    rw [wedgeAt,Graph.Defect.Intrinsic.block,Graph.Defect.Intrinsic.edgeDegree]
    split
    · let F := graphFrame n m (h+r) (t+s)
      let φ := (Graph.Defect.along h t r s).comp (B.edgeMap a)
      exact ⟨vecsAlong F φ p,vecsAlong_length _ _ _,by rw [Pi.list_prod_apply,formsAlong_apply F φ (p := p) (hp a)]⟩
    · let F := graphFrame n m (h+r) (t+s)
      exact ⟨vecsAlong F (B.edgeMap a) p,vecsAlong_length _ _ _,by rw [Pi.list_prod_apply,formsAlong_apply F (B.edgeMap a) (p := p) (hp a)]⟩
  obtain ⟨u,hu,hi⟩ := hw i
  obtain ⟨v,hv,hj⟩ := hw j
  rw [hi,hj,Grassmann.prod_mul_prod_comm,hu,hv]

private theorem along_relabel {H T : ℕ} (φ : X n m h t r s →L[ℝ] SpaceTime H T)
    (hφ : 0 < (φ (permTimes e.symm p)).2) :
    (formsAlong (graphFrame n m (h+r) (t+s)) (φ.comp (permTimes e.symm))).prod p =
      Grassmann.relabel (permDir e.symm) ((formsAlong (graphFrame n m (h+r) (t+s)) φ).prod
        (permTimes e.symm p)) := by
  rw [Pi.list_prod_apply,Pi.list_prod_apply,formsAlong_apply _ φ (p := permTimes e.symm p) hφ,
    formsAlong_apply _ (φ.comp (permTimes e.symm)) (p := p) (show 0 < ((φ.comp (permTimes e.symm)) p).2 from hφ),
    vecsAlong_comp (graphFrame n m (h+r) (t+s)) (graphFrame n m (h+r) (t+s)) (permTimes e.symm) (permDir e.symm)
      (fun j => (permTimes_frame e.symm j).1) (fun j => (permTimes_frame e.symm j).2),
    map_list_prod,List.map_map,List.map_map]
  congr 1
  exact List.map_congr_left fun v _ => by simp [Grassmann.relabel,ExteriorAlgebra.map_apply_ι]

include he hp in
theorem wedge_move (i : Fin m) :
    wedgeAt (B.permEdges e.symm) J' p i =
      Grassmann.relabel (permDir e.symm) (wedgeAt B E (permTimes e.symm p) (e.symm i)) := by
  have hi : i ∈ J' ↔ e.symm i ∈ E := by simpa using he (e.symm i)
  have ht : 0 < ((permTimes e.symm p).2 (e.symm i)) := by simpa [permTimes_apply] using hp i
  simp only [wedgeAt,Graph.Defect.Intrinsic.block,hi,Graph.permEdges_edgeMap]
  split
  · exact along_relabel e p ((Graph.Defect.along h t r s).comp (B.edgeMap (e.symm i))) ht
  · exact along_relabel e p (B.edgeMap (e.symm i)) ht

end HTProof.Pairing.Defect.Intrinsic.Momentum
end
