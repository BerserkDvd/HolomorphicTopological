module

public import HTProof.Universal.IntrinsicEdgeSlots

/-!
# Contraction of an extended mixed propagator product

Section 7, U8(d). Before differentiation use the full Gaussian on
the uncollapsed positions. On the partial diagonal, the projected
product agrees with the propagators of the contracted graph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (E : Finset (Fin m)) (C : Finset (Fin n))

theorem cut_edge (p : X n m h t r s) (e : Fin (G.edgeSet C)ᶜ.card)
    (hp : 0 < p.2 (G.outerEdge C e)) :
    cutPull D G C h t r s
      ((adjust E t s (G.outerEdge C e) * weightAt 0 (G.edgeMap (G.outerEdge C e) p)) •
        ((vectors D G E p (G.outerEdge C e)).map (ExteriorAlgebra.ι ℂ)).prod) =
      ExteriorAlgebra.map (diagFrame D C _ h t r s)
        (piece (G.exteriorEdges C) (outerSpecies G E C) h t r s e (p.1,edgeTimes G C p.2)) := by
  have ha : adjust E t s (G.outerEdge C e) = adjust (outerSpecies G E C) t s e := by
    simp [adjust,outerSpecies]
  rw [piece_slots (G.exteriorEdges C) (outerSpecies G E C) (p.1,edgeTimes G C p.2) e hp,cutPull,map_smul,map_smul,slot_product,slot_product,
    cut_slots,ha,excise_point G C]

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
