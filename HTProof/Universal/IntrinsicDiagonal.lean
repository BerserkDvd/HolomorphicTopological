module

public import HTProof.Universal.IntrinsicEdgeSlots

/-!
# Recovering the quotient propagators

Section 7, U8(d). Projection on the partial diagonal restores the intrinsic
heat weights on exactly those edges that were intrinsic before contraction.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (E : Finset (Fin m)) (C : Finset (Fin n))

theorem diagonal_product (had : E ⊆ G.edgeSet D)
    (x : Positions (Cᶜ.card+1) (h+r) (t+s)) (ν : Times (G.edgeSet C)ᶜ.card)
    (ht : ∀ e, 0 < ν e) (ho : On (outerMarks D C) (x,ν)) :
    ExteriorAlgebra.map (diagFrame D C _ h t r s)
      ((List.ofFn (piece (G.exteriorEdges C) (outerSpecies G E C) h t r s)).prod
        (x ∘ collapse C,ν)) =
    product (outerMarks D C) (G.contract C) (outerSpecies G E C) h t r s 0 (x,ν) := by
  simp only [product,List.ofFn_eq_map,Pi.list_prod_apply,map_list_prod,List.map_map,
    Function.comp_def,Pi.zero_apply]
  refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
  have hv := diagonal_slots G E D C x ν e
  simp only [Function.comp_def] at hv
  rw [← project_piece _ _ _ (outer_allowed had) ho e (ht e),
    piece_slots (G.exteriorEdges C) _ (fun i => x (collapse C i),ν) e (ht e),
    piece_slots (G.contract C) _ (x,ν) e (ht e),map_smul,map_smul,
    slot_product,slot_product,hv]
  rfl

end HTProof.Graph.Defect.Intrinsic
end
