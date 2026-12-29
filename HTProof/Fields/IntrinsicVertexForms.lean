module

public import HTProof.Fields.IntrinsicPermutationKernel

/-!
# The integrand of a graph under a permutation of the vertices

Layer F, for statement D8 of `SPEC.md`, section 7. Let the vertices of a graph with bulk and defect
vertices be renumbered by `π`, and let the test form be renumbered in the same way (`permForm`).
Then the integrand is obtained from that of the original graph by the renumbering of the positions
and of their differentials (`vertex_source`). No sign occurs here.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
set_option maxHeartbeats 290000
open Graph Graph.Defect Graph.Defect.Intrinsic Koszul MeasureTheory
open Grassmann GraphDir
variable {n m k h t r s : ℕ}
variable (B : Graph n m) (E : Finset (Fin m)) (π : Equiv.Perm (Fin n))
  (p : X n m h t r s) (hp : ∀ i, 0 < p.2 i)

private theorem vertex_relabel {H T : ℕ} (φ : X n m h t r s →L[ℝ] SpaceTime H T)
    (hφ : 0 < (φ (permPos π p)).2) :
    (formsAlong (graphFrame n m (h+r) (t+s)) (φ.comp (permPos π))).prod p =
      Grassmann.relabel (permDirV π) ((formsAlong (graphFrame n m (h+r) (t+s)) φ).prod
        (permPos π p)) := by
  rw [Pi.list_prod_apply,Pi.list_prod_apply,formsAlong_apply _ φ (p := permPos π p) hφ,
    formsAlong_apply _ (φ.comp (permPos π)) (p := p) (show 0 < ((φ.comp (permPos π)) p).2 from hφ),
    vecsAlong_comp (graphFrame n m (h+r) (t+s)) (graphFrame n m (h+r) (t+s)) (permPos π) (permDirV π)
      (fun j => (permPos_frame π j).1) (fun j => (permPos_frame π j).2),
    map_list_prod,List.map_map,List.map_map]
  congr 1
  exact List.map_congr_left fun v _ => by simp [Grassmann.relabel,ExteriorAlgebra.map_apply_ι]


include hp in
/-- The form of an edge after a renumbering of the vertices. -/
theorem wedge_vertices (i : Fin m) :
    wedgeAt (B.permVertices π) E p i =
      Grassmann.relabel (permDirV π) (wedgeAt B E (permPos π p) i) := by
  simp only [wedgeAt,Graph.Defect.Intrinsic.block,Graph.permVertices_edgeMap]
  split
  · exact vertex_relabel π p ((Graph.Defect.along h t r s).comp (B.edgeMap i)) (hp i)
  · exact vertex_relabel π p (B.edgeMap i) (hp i)

include hp in
/-- The product of the forms of all edges after a renumbering of the vertices. -/
theorem blocks_vertices :
    (blocks (B.permVertices π) E h t r s).prod p = Grassmann.relabel (permDirV π)
      ((blocks B E h t r s).prod (permPos π p)) := by
  rw [blocks_at,blocks_at,map_list_prod,List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext (wedge_vertices B E π p hp))

/-- The scalar factor of the integrand after a renumbering of the vertices. -/
theorem weight_vertices :
    Graph.Defect.Intrinsic.weight (B.permVertices π) E p =
    Graph.Defect.Intrinsic.weight B E (permPos π p) := by
  simp only [Graph.Defect.Intrinsic.weight,anchoredWeight,planeWave,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero,Graph.lift_anchoredEdgeMap,Graph.permVertices_edgeMap]
  rfl

variable (q : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

include hp in
/-- **The integrand of a graph after a renumbering of the vertices** and of the test form. -/
theorem vertex_source :
    Graph.Defect.Intrinsic.source (B.permVertices π) E q (permForm π a) p =
      Grassmann.relabel (permDirV π) (Graph.Defect.Intrinsic.source B E q a (permPos π p)) := by
  simp only [Graph.Defect.Intrinsic.source,Graph.Defect.Intrinsic.kernel,Pi.mul_apply,
    Form.ofFun,map_mul (Grassmann.relabel (permDirV π)),AlgHom.commutes,← posEmbed_relabel,
    blocks_vertices B E π p hp,weight_vertices,Graph.Defect.Intrinsic.mult,
    Graph.zFactor,Graph.lift_anchoredEdgeMap,Graph.permVertices_edgeMap]
  rfl

end HTProof.Pairing.Defect.Intrinsic.Momentum
end
