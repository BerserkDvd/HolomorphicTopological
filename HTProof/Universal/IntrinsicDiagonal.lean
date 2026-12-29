module

public import HTProof.Universal.IntrinsicEdgeSlots

/-!
# The propagators of the contracted graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph `G` with defect edges, and take the propagators of the edges outside `G[C]`, extended to all
positions in the bulk (`piece`). Let the vertices in `C` have the same position, let the
differentials of their positions be identified, and let the vertices of the contracted graph `G(C)`
which belong to the defect lie on it. Then the product of these forms is the product of the
propagators of `G(C)` (`diagonal_product`). The defect edges of `G(C)` are those of its edges which
were defect edges of `G`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (E : Finset (Fin m)) (C : Finset (Fin n))

/-- **The product of the propagators of the contracted graph** is the product of the extended
propagators of the edges outside `G[C]`, at equal positions of the vertices in `C` and after the
identification of their differentials. -/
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
    map_prod_ι,map_prod_ι,hv]
  rfl

end HTProof.Graph.Defect.Intrinsic
end
