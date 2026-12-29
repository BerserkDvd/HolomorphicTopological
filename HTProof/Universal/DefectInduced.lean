module

public import HTProof.Universal.DefectLaman
public import HTProof.Universal.GraphContract

/-!
# The graph induced on a set of vertices with `τ = 0`

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The vertices in `D` lie on the
defect. For a set `C` of vertices let `τ(C)` be the number `τ` of the graph induced on `C` (`tau`).
Let `τ(C) = 0`, and suppose that `τ ≥ 0` for every set of vertices which contains an edge
(`Sparse`).

* `inner_laman`: the graph induced on `C`, with the vertices `innerMarks D C` on the defect,
  satisfies the condition `Laman`: the number `τ` is zero for the whole graph and nonnegative for
  every set of vertices which contains an edge. For a set of its vertices this number is the same as
  in the original graph (`tau_inner`).
* `ends_tight`: if `C` contains an edge, the ends of the edges in `C` form a set with the same
  edges, for which `τ` is zero as well. If the defect is a point, this set can be smaller than `C`.
* `Laman.connected`: a graph which satisfies `Laman` and in which every vertex is an end of an edge
  (`Full`) is connected.
* `bulk_laman`: a graph without vertices on the defect which satisfies `Laman` is a Laman graph in
  the sense of `SPEC.md`, section 3.1 (`Graph.Laman`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open scoped Classical
variable {n m h t r s : ℕ} {D A C : Finset (Fin n)} {G : Graph n m}

/-- The set of the ends of the edges in `S`. -/
def ends (G : Graph n m) (S : Finset (Fin m)) := S.image G.src ∪ S.image G.tgt

/-- The ends of the edges in `S` lie in `C` if and only if all edges in `S` are edges of the graph
induced on `C`. -/
theorem ends_le {S : Finset (Fin m)} : ends G S ⊆ C ↔ S ⊆ G.edgeSet C := by
  constructor
  · intro ha e he
    exact (G.mem_edgeSet C e).mpr ⟨ha (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
      ha (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩
  · intro ha v hv
    rcases Finset.mem_union.mp hv with h|h
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact ((G.mem_edgeSet C _).mp (ha he)).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact ((G.mem_edgeSet C _).mp (ha he)).2

/-- If `S ⊆ U`, the ends of the edges in `S` are also ends of edges in `U`. -/
theorem ends_mono {S U : Finset (Fin m)} (hs : S ⊆ U) : ends G S ⊆ ends G U :=
  Finset.union_subset_union (Finset.image_mono _ hs) (Finset.image_mono _ hs)

/-- If vertices are removed from a set such that the edges in it remain the same, its number `τ`
does not increase. -/
theorem shrink_tau (ha : A ⊆ C) (he : G.edgeSet A = G.edgeSet C) :
    tau D G A h t r s ≤ tau D G C h t r s := by
  have h₀ := Finset.card_sdiff_add_card_inter A D
  have h₁ := Finset.card_sdiff_add_card_inter C D
  have h₂ := Finset.card_le_card (Finset.sdiff_subset_sdiff ha (Finset.Subset.refl D))
  have h₃ := Finset.card_le_card ha
  have hx : (C ∩ D).card - 1 ≤ ((A ∩ D).card - 1) + (C.card - A.card) := by omega
  have hy := Nat.mul_le_mul_right (r+s) hx
  have hz := Nat.mul_le_mul_right (h+t) h₃
  rw [tau,tau,Graph.tau,Graph.tau,← edgeSet_card,← edgeSet_card,he,loss,loss]
  zify [h₃] at hy hz
  push_cast
  nlinarith

/-- Let the graph satisfy `Sparse`, and let `C` be a set of vertices which contains an edge, with
`τ(C) = 0`. Then the ends of the edges in `C` form a set with the same edges, for which `τ` is zero
as well. -/
theorem ends_tight (hs : Sparse D G h t r s) (ht : tau D G C h t r s = 0)
    (he : (G.edgeSet C).Nonempty) :
    G.edgeSet (ends G (G.edgeSet C)) = G.edgeSet C ∧
    tau D G (ends G (G.edgeSet C)) h t r s = 0 := by
  have h := ends_le.mpr (Finset.Subset.refl (G.edgeSet C))
  have h' := (G.edgeSet_mono h).antisymm (ends_le.mp (Finset.Subset.refl _))
  refine ⟨h',le_antisymm ((shrink_tau h h').trans ht.le) (hs _ ?_)⟩
  rw [← edgeSet_card,h']
  exact Finset.card_pos.mpr he

/-- The vertices on the defect of the graph induced on `C`. -/
def innerMarks (D C : Finset (Fin n)) :=
  Finset.univ.filter fun i => (innerVertex C i).val ∈ D

/-- The graph induced on `C` has a vertex on the defect if and only if `C` contains one. -/
theorem innerMarks_nonempty : (innerMarks D C).Nonempty ↔ (C ∩ D).Nonempty := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,Finset.mem_inter.mpr ⟨(innerVertex C i).prop,(Finset.mem_filter.mp hi).2⟩⟩
  · rintro ⟨v,hv⟩
    obtain ⟨hv,hD⟩ := Finset.mem_inter.mp hv
    exact ⟨(innerVertex C).symm ⟨v,hv⟩,by simp [innerMarks,hD]⟩

/-- A set of vertices of the graph induced on `C`, as a set of vertices of the whole graph. -/
def liftSet (C : Finset (Fin n)) (U : Finset (Fin C.card)) :=
  U.image fun i => (innerVertex C i).val

/-- The set of all vertices of the graph induced on `C` is `C`. -/
theorem liftSet_top : liftSet C Finset.univ = C := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact (innerVertex C i).prop
  · intro hv
    exact Finset.mem_image.mpr ⟨(innerVertex C).symm ⟨v,hv⟩,Finset.mem_univ _,by simp⟩

/-- The number `τ` of a set of vertices of the induced graph is that of the same set in the whole
graph. -/
theorem tau_inner (U : Finset (Fin C.card)) :
    tau (innerMarks D C) (G.induced C) U h t r s = tau D G (liftSet C U) h t r s := by
  have hh : liftSet C (U ∩ innerMarks D C) = liftSet C U ∩ D := by
    ext v
    simp only [liftSet,Finset.mem_image,Finset.mem_inter,innerMarks,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,⟨hi,hd⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,hd⟩
    · rintro ⟨⟨i,hi,rfl⟩,hd⟩
      exact ⟨i,⟨hi,hd⟩,rfl⟩
  have hcard (F : Finset (Fin C.card)) : (liftSet C F).card = F.card :=
    Finset.card_image_of_injective _ fun _ _ h => (innerVertex C).injective (Subtype.ext h)
  rw [tau,tau,Graph.tau_induced,loss,loss,← hh,hcard]
  rfl

/-- If the graph satisfies `Sparse` and `τ(C) = 0`, the graph induced on `C` satisfies `Laman`. -/
theorem inner_laman (hs : Sparse D G h t r s) (ht : tau D G C h t r s = 0) :
    Laman (innerMarks D C) (G.induced C) h t r s := by
  constructor
  · rwa [tau_inner,liftSet_top]
  intro U hu
  rw [tau_inner]
  apply hs
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos hu
  have he := ((G.induced C).mem_edgeList U i).mp hi
  refine List.length_pos_of_mem (a := (G.innerEdge C i).val) ((G.mem_edgeList _ _).mpr ?_)
  exact ⟨Finset.mem_image.mpr ⟨_,he.1,by simp [induced]⟩,
    Finset.mem_image.mpr ⟨_,he.2,by simp [induced]⟩⟩

/-- Every vertex is an end of an edge. -/
def Full (G : Graph n m) : Prop := ∀ v, ∃ e, G.src e = v ∨ G.tgt e = v

/-- If `C` is the set of the ends of the edges in `C`, every vertex of the induced graph is an end
of an edge. -/
theorem inner_full (he : ends G (G.edgeSet C) = C) : Full (G.induced C) := by
  intro i
  have hm : (innerVertex C i).val ∈ ends G (G.edgeSet C) := he.symm ▸ (innerVertex C i).prop
  rcases Finset.mem_union.mp hm with h | h
  · obtain ⟨e,he,h⟩ := Finset.mem_image.mp h
    obtain ⟨j,hj⟩ := (G.innerEdge C).surjective ⟨e,he⟩
    refine ⟨j,.inl ((innerVertex C).injective (Subtype.ext ?_))⟩
    simp [induced,hj,h]
  · obtain ⟨e,he,h⟩ := Finset.mem_image.mp h
    obtain ⟨j,hj⟩ := (G.innerEdge C).surjective ⟨e,he⟩
    refine ⟨j,.inr ((innerVertex C).injective (Subtype.ext ?_))⟩
    simp [induced,hj,h]

/-- A graph which satisfies `Laman` and in which every vertex is an end of an edge is connected. -/
theorem Laman.connected (hl : Laman D G h t r s) (hf : Full G) : G.Connected := by
  classical
  intro v w
  by_contra hn
  let A := Finset.univ.filter fun u => Relation.ReflTransGen G.Adj v u
  have ha (u) : u ∈ A ↔ Relation.ReflTransGen G.Adj v u := by simp [A]
  have hv : v ∈ A := (ha _).mpr .refl
  have hw : w ∈ Aᶜ := Finset.mem_compl.mpr (mt (ha _).mp hn)
  have he (e) : G.src e ∈ A ↔ G.tgt e ∈ A := by
    rw [ha, ha]
    exact ⟨fun h => h.tail ⟨e, Or.inl ⟨rfl, rfl⟩⟩, fun h => h.tail ⟨e, Or.inr ⟨rfl, rfl⟩⟩⟩
  have hcut : G.edgeSet A ∪ G.edgeSet Aᶜ = G.edgeSet Finset.univ := by
    ext e
    simp only [Finset.mem_union, mem_edgeSet, Finset.mem_compl, he e]
    simp
    exact Classical.em _
  have hdis : Disjoint (G.edgeSet A) (G.edgeSet Aᶜ) := by
    refine Finset.disjoint_left.mpr fun e h h' => ?_
    exact Finset.mem_compl.mp ((G.mem_edgeSet _ _).mp h').1 ((G.mem_edgeSet _ _).mp h).1
  have hcount : (G.edgeSet Finset.univ).card = (G.edgeSet A).card + (G.edgeSet Aᶜ).card := by
    rw [← hcut, Finset.card_union_of_disjoint hdis]
  have hncard : (Finset.univ : Finset (Fin n)).card = A.card + Aᶜ.card := by
    rw [Finset.card_univ, Finset.card_add_card_compl]
  have hpos (u) (B : Finset (Fin n)) (hu : u ∈ B)
      (hb : ∀ e, G.src e ∈ B ↔ G.tgt e ∈ B) : 0 ≤ tau D G B h t r s := by
    apply hl.2
    obtain ⟨e,hv⟩ := hf u
    apply List.length_pos_of_mem (a := e)
    rw [G.mem_edgeList,hb]
    rcases hv with rfl|rfl
    · exact ⟨(hb _).mp hu,(hb _).mp hu⟩
    · exact ⟨hu,hu⟩
  have h1 := hpos v A hv he
  have h2 := hpos w Aᶜ hw (by simp [he])
  have hd : (A ∩ D).card + (Aᶜ ∩ D).card = D.card := by
    have hdis' : Disjoint (A ∩ D) (Aᶜ ∩ D) := Finset.disjoint_left.mpr fun _ hu hu' =>
      Finset.mem_compl.mp (Finset.mem_inter.mp hu').1 (Finset.mem_inter.mp hu).1
    rw [← Finset.card_union_of_disjoint hdis',← Finset.union_inter_distrib_right,
      Finset.union_compl,Finset.univ_inter]
  have hle : D.card - 1 ≤ ((A ∩ D).card - 1) + ((Aᶜ ∩ D).card - 1) + 1 := by omega
  have hm := Nat.mul_le_mul_right (r+s) hle
  have h0 := hl.1
  simp only [tau,Graph.tau,← edgeSet_card,loss,Finset.univ_inter] at h0 h1 h2
  rw [hcount,hncard] at h0
  zify at hm
  push_cast at h0 h1 h2
  nlinarith

/-- If no vertex lies on the defect and the defect is smaller than the bulk, a graph which satisfies
`Laman` is a Laman graph in the bulk (`Graph.Laman`). -/
theorem bulk_laman (hc : 0 < r+s) (hl : Laman ∅ G h t r s) :
    G.Laman (h+r) (t+s) := by
  constructor
  · simpa [tau,loss] using hl.1
  intro A ha
  by_cases he : 0 < (G.edgeList A).length
  · simpa [tau,loss] using hl.2 A he
  have hz : (G.edgeList A).length = 0 := by omega
  rw [Graph.tau,hz]
  zify at ha hc
  push_cast
  nlinarith

end HTProof.Graph.Defect
end
