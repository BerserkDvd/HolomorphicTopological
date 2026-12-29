module

public import HTProof.Universal.DefectContract
public import HTProof.Universal.IntrinsicLaman

/-!
# The exponents of the contracted graph, with defect edges

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let a set `C` of vertices of a
graph with a set `E` of defect edges be contracted to one new vertex. This vertex is on the defect
if a vertex of `C` is. An edge outside `G[C]` is a defect edge of the contracted graph if it was one
before (`outerSpecies`). So a bulk edge remains a bulk edge, also if both of its ends are on the
defect after the contraction.

* `contract_tau`, `contract_tau_out`: let `U` be a set of vertices of the contracted graph `G(C)`
  and `U'` the set of the vertices of `G` over it. Then `τ(G(C)[U])` is `τ(G[U']) - τ(G[C]) - 1` if
  `U` contains the new vertex, and `τ(G[U'])` otherwise.
* `quotient_sparse`, `maximal_of_sparse`: let `τ(G[C]) = 0`. If `τ ≥ 0` holds for the induced graphs
  of `G` with an edge, and the edge set of `G[C]` is maximal among those of the sets with `τ = 0`,
  then `τ ≥ 0` holds for the induced graphs of `G(C)` with an edge. Conversely, this condition on
  `G(C)` implies that the edge set of `G[C]` is maximal, if `G[C]` has an edge and no vertex without
  edges.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} {D C : Finset (Fin n)} {G : Graph n m}
  {E : Finset (Fin m)} {U : Finset (Fin (Cᶜ.card+1))}

/-- The defect edges of the graph in which `C` is contracted: the edges outside `G[C]` which are in
`E`. -/
def outerSpecies (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n)) :=
  Finset.univ.filter fun i => (G.outerEdge C i).val ∈ E

/-- The defect edges of the contracted graph join vertices on the defect. -/
theorem outer_allowed (ha : E ⊆ G.edgeSet D) :
    outerSpecies G E C ⊆ (G.contract C).edgeSet (outerMarks D C) := by
  intro i hi
  obtain ⟨hs,ht⟩ := (G.mem_edgeSet _ _).mp (ha (Finset.mem_filter.mp hi).2)
  exact (mem_edgeSet _ _ _).mpr ⟨Finset.mem_image_of_mem _ hs,Finset.mem_image_of_mem _ ht⟩

/-- The number of the defect edges in a set `U` of vertices of the contracted graph: they are the
defect edges of `G` over `U` which are not in `G[C]`. -/
theorem outer_count :
    ((G.contract C).edgeSet U ∩ outerSpecies G E C).card =
      ((G.edgeSet (Graph.expand C U) ∩ E) \ (G.edgeSet C ∩ E)).card := by
  refine Finset.card_bij (fun j _ => (G.outerEdge C j).val) ?_
    (fun _ _ _ _ h => (G.outerEdge C).injective (Subtype.ext h)) ?_
  · intro i hi
    obtain ⟨hu,he⟩ := Finset.mem_inter.mp hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨?_,(Finset.mem_filter.mp he).2⟩,
      fun h => Finset.mem_compl.mp (G.outerEdge C i).prop (Finset.mem_inter.mp h).1⟩
    rw [mem_edgeSet,mem_expand,mem_expand]
    exact ((G.contract C).mem_edgeSet U i).mp hu
  · intro e he
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hm,hi⟩ := Finset.mem_inter.mp hm
    obtain ⟨j,hj⟩ := (G.outerEdge C).surjective ⟨e,Finset.mem_compl.mpr
      (fun h => hn (Finset.mem_inter.mpr ⟨h,hi⟩))⟩
    have hj' : (G.outerEdge C j).val = e := congrArg Subtype.val hj
    refine ⟨j,Finset.mem_inter.mpr ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'.symm ▸ hi⟩⟩,hj'⟩
    simp only [mem_edgeSet,contract,hj',mem_expand] at hm ⊢
    exact hm

/-- Let `U` be a set of vertices of the contracted graph which contains the new vertex. Its exponent
is `τ(G[U']) - τ(G[C]) - 1` for the set `U'` of the vertices of `G` over `U`. -/
theorem contract_tau (hl : Fin.last _ ∈ U) :
    tau (outerMarks D C) (G.contract C) (outerSpecies G E C) U h t r s =
      tau D G E (Graph.expand C U) h t r s - tau D G E C h t r s - 1 := by
  have he := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_inter (G.edgeSet_mono (subset_expand C hl)) (Finset.Subset.refl E))
  rw [tau,tau,tau,Defect.contract_tau hl,outer_count]
  zify at he
  linear_combination (r+s : ℤ) * he

/-- Let `U` be a set of vertices of the contracted graph which does not contain the new vertex. Its
exponent is `τ(G[U'])` for the set `U'` of the vertices of `G` over `U`. -/
theorem contract_tau_out (hl : Fin.last _ ∉ U) :
    tau (outerMarks D C) (G.contract C) (outerSpecies G E C) U h t r s =
      tau D G E (Graph.expand C U) h t r s := by
  have hd : Disjoint (G.edgeSet (Graph.expand C U) ∩ E) (G.edgeSet C ∩ E) := by
    refine Finset.disjoint_left.mpr fun i hi hj => hl ?_
    have hv := ((G.mem_edgeSet _ i).mp (Finset.mem_inter.mp hi).1).1
    rw [mem_expand,(collapse_last _ _).mpr ((G.mem_edgeSet _ _).mp (Finset.mem_inter.mp hj).1).1] at hv
    exact hv
  rw [tau,tau,Defect.contract_tau_out hl,outer_count,Finset.sdiff_eq_self_of_disjoint hd]

/-- If `τ(G[C]) = 0` and the edge set of `G[C]` is maximal among those of the sets with `τ = 0`, the
contracted graph inherits the condition `τ ≥ 0` for its induced graphs with an edge. -/
theorem quotient_sparse (hs : Sparse D G E h t r s) (ht : tau D G E C h t r s = 0)
    (hm : ∀ A, tau D G E A h t r s = 0 → G.edgeSet C ⊆ G.edgeSet A →
      G.edgeSet A ⊆ G.edgeSet C) :
    Sparse (outerMarks D C) (G.contract C) (outerSpecies G E C) h t r s := by
  intro U hu
  rw [← edgeSet_card,contract_edge_card] at hu
  obtain ⟨e,he⟩ := Finset.card_pos.mp hu
  obtain ⟨he,hout⟩ := Finset.mem_sdiff.mp he
  have hpos := hs (Graph.expand C U) (List.length_pos_of_mem (List.mem_toFinset.mp he))
  by_cases hl : Fin.last _ ∈ U
  · rw [contract_tau hl,ht]
    have hn : tau D G E (Graph.expand C U) h t r s ≠ 0 := fun hh =>
      hout (hm _ hh (G.edgeSet_mono (subset_expand C hl)) he)
    omega
  · rw [contract_tau_out hl]
    exact hpos

/-- Let `τ(G[C]) = 0`, and let `G[C]` have an edge and no vertex without edges. If the contracted
graph satisfies `τ ≥ 0` for its induced graphs with an edge, the edge set of `G[C]` is maximal:
every set `A` with `τ(G[A]) = 0` whose induced graph contains the edges of `G[C]` has no further
edges. -/
theorem maximal_of_sparse (he : ends G (G.edgeSet C) = C)
    (hne : (G.edgeSet C).Nonempty) (ht : tau D G E C h t r s = 0)
    (hs : Sparse (outerMarks D C) (G.contract C) (outerSpecies G E C) h t r s)
    (A : Finset (Fin n)) (ha : tau D G E A h t r s = 0) (hsub : G.edgeSet C ⊆ G.edgeSet A) :
    G.edgeSet A ⊆ G.edgeSet C := by
  have hca : C ⊆ A := by simpa only [he] using ends_le.mpr hsub
  let U := A.image (collapse C)
  obtain ⟨i,hi⟩ := hne
  have hv := ((G.mem_edgeSet C i).mp hi).1
  have hl : Fin.last _ ∈ U := Finset.mem_image.mpr ⟨_,hca hv,(collapse_last C _).mpr hv⟩
  have hex : Graph.expand C U = A := expand_image C hca
  intro e he
  by_contra hout
  have hu : 0 < ((G.contract C).edgeList U).length := by
    rw [← edgeSet_card,contract_edge_card,hex]
    exact Finset.card_pos.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,hout⟩⟩
  have h := hs U hu
  rw [contract_tau hl,hex,ha,ht] at h
  norm_num at h

end HTProof.Graph.Defect.Intrinsic
end
