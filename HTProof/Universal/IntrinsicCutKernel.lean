module

public import HTProof.Universal.IntrinsicCurrent
public import HTProof.Universal.IntrinsicCutAction
public import HTProof.Universal.IntrinsicEdgeSlots

/-!
# The propagators outside a contracted set of vertices

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph `G` with defect edges. The graph `exteriorEdges C` has all vertices of `G` and only the
edges outside `G[C]`. The propagators of the defect edges are extended to all positions in the bulk
(`piece`).

* `cut_edge`, `cut_outside`: if the differentials of the positions of the vertices in `C` are
  identified, while the positions remain different, the product of the propagators outside `G[C]`
  becomes the image of the product of the extended propagators of `exteriorEdges C`.
* `scalar_exterior`: so the function `cutScalar`, on which the polynomial of `G[C]` acts, is the
  function `pieceTest` of the graph `exteriorEdges C`. The rules for derivatives in
  `IntrinsicCurrent.lean` apply to it.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (E : Finset (Fin m)) (C : Finset (Fin n))

/-- The propagator of one edge outside `G[C]`, after the identification of the differentials, is the
image of the extended propagator of this edge in the graph `exteriorEdges C`. -/
theorem cut_edge (p : X n m h t r s) (e : Fin (G.edgeSet C)ᶜ.card)
    (hp : 0 < p.2 (G.outerEdge C e)) :
    cutPull D G C h t r s
      ((adjust E t s (G.outerEdge C e) * weightAt 0 (G.edgeMap (G.outerEdge C e) p)) •
        ((vectors D G E p (G.outerEdge C e)).map (ExteriorAlgebra.ι ℂ)).prod) =
      ExteriorAlgebra.map (diagFrame D C _ h t r s)
        (piece (G.exteriorEdges C) (outerSpecies G E C) h t r s e (p.1,edgeTimes G C p.2)) := by
  have ha : adjust E t s (G.outerEdge C e) = adjust (outerSpecies G E C) t s e := by
    simp [adjust,outerSpecies]
  rw [piece_slots (G.exteriorEdges C) (outerSpecies G E C) (p.1,edgeTimes G C p.2) e hp,cutPull,
    map_smul,map_smul,map_prod_ι,map_prod_ι,cut_slots,ha,excise_point G C]

/-- The product of the propagators outside `G[C]`, after the identification of the differentials, is
the image of the product of the extended propagators of the graph `exteriorEdges C`. -/
theorem cut_outside (p : X n m h t r s) (hp : ∀ e, 0 < p.2 (G.outerEdge C e)) :
    cutPull D G C h t r s (outside D G E C p) =
      ExteriorAlgebra.map (diagFrame D C _ h t r s)
        ((List.ofFn (piece (G.exteriorEdges C) (outerSpecies G E C) h t r s)).prod
          (p.1,edgeTimes G C p.2)) := by
  have he : spectatorsList G C =
      ((List.finRange m).filter fun i => i ∈ (G.edgeSet C)ᶜ) := by
    simp only [spectatorsList,Finset.mem_compl]
  rw [outside,he,sorted_filter]
  simp only [List.ofFn_eq_map,Pi.list_prod_apply,map_list_prod,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun e _ => cut_edge D G E C p e (hp e))

/-- **The function `cutScalar`** is the function `pieceTest` of the graph with all vertices and with
the edges outside `G[C]`, for the top coefficient after the identification of the differentials. -/
theorem scalar_exterior {k : ℕ} (u : Fin k → Fin m × Fin (h+r))
    (a : TestForm n (h+r) (t+s)) (τ : ↥(G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    cutScalar D G E C u a τ =
      pieceTest (G.exteriorEdges C) (outerSpecies G E C) (outerTimes G C τ) (diagTop D C _ h t r s) (G.outerWord C u) a := by
  funext x
  let p := (x,frozen (G.edgeSet C) τ)
  have hp : ∀ e, 0 < p.2 (G.outerEdge C e) := by
    change ∀ e, 0 < edgeTimes G C (frozen (G.edgeSet C) τ) e
    rw [times_frozen]
    exact fun _ => hτ _
  change outsideShift G C u p * coeff Finset.univ (_ * cutPull D G C h t r s (outside D G E C p)) = _
  rw [cut_outside D G E C p hp,pieceTest,diagTop,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    map_mul (ExteriorAlgebra.map _),diag_pos,zFactor_list]
  simp only [outsideShift,p,times_frozen,excise_point G C]

end HTProof.Graph.Defect.Intrinsic
end
