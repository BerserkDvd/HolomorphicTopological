module

public import HTProof.Fields.IntrinsicVertexForms
public import HTProof.Universal.IntrinsicVolumeVertex

/-!
# The amplitude of a graph under a permutation of the vertices

Layer F, for statement D8 of `SPEC.md`, section 7. Let `π` be a permutation of the vertices of a
graph which maps the set `D` of the defect vertices to the set `E`. The amplitude at the scale `L`
of the graph with renumbered vertices, for the renumbered test form, is the amplitude of the
original graph times the sign `(-1)^vertexInv` for the new order of the volume forms of the vertices
(`mixed_vertices`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
set_option maxHeartbeats 195000
open Graph Graph.Defect Koszul MeasureTheory
open Graph.Defect.Intrinsic (position_top)
variable {n m k h t r s : ℕ}
variable (D E : Finset (Fin n)) (π : Equiv.Perm (Fin n))
  (he : ∀ i, π i ∈ E ↔ i ∈ D)
  (B : Graph n m) (F : Finset (Fin m)) (a : TestForm n (h+r) (t+s))
  (q : Fin k → Fin m × Fin (h+r)) (hf : F ⊆ B.edgeSet D)

include he hf

/-- The integral over the positions at fixed times after a renumbering of the vertices. -/
theorem mixed_fibre_vertices {τ : Times m} (ht : ∀ i, 0 < τ i) :
    Graph.Defect.Intrinsic.positionFibre E (B.permVertices π) F q (permForm π a) τ =
      (-1 : ℂ)^vertexInv D π h t r s * Graph.Defect.Intrinsic.positionFibre D B F q a τ := by
  have hj : F ⊆ (B.permVertices π).edgeSet E := by
    intro i hi
    obtain ⟨hu,hv⟩ := (Graph.mem_edgeSet _ _ i).mp (hf hi)
    exact (Graph.mem_edgeSet _ _ i).mpr ⟨(he _).mpr hu,(he _).mpr hv⟩
  rw [Graph.Defect.Intrinsic.positionFibre,Graph.Defect.Intrinsic.positionFibre,
    ← integral_const_mul,← (config_volume D E π he).integral_comp']
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  have hx : permPos π (ambient E (changeConfig D E π h t r s he x,τ)) = ambient D (x,τ) :=
    Prod.ext (funext (config_merge D E π he x)) rfl
  rw [Graph.Defect.Intrinsic.position_top _ _ _ hj ht,
    Graph.Defect.Intrinsic.position_top _ _ _ hf ht,
    vertex_source B F π _ ht,hx,top_vertices D E π he]

/-- **The amplitude at the scale `L` after a renumbering of the vertices** and of the test form. -/
theorem mixed_vertices (L : ℝ) :
    Graph.Defect.Intrinsic.graphValue E (B.permVertices π) F q (permForm π a) L =
      (-1 : ℂ)^vertexInv D π h t r s * Graph.Defect.Intrinsic.graphValue D B F q a L := by
  rw [Graph.Defect.Intrinsic.graphValue,Graph.Defect.Intrinsic.graphValue,← integral_const_mul]
  exact setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun τ hτ =>
    mixed_fibre_vertices D E π he B F a q hf (fun i => (hτ i (Set.mem_univ _)).1)

end HTProof.Pairing.Defect.Intrinsic.Momentum
end
