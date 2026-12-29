module

public import HTProof.Universal.DefectInduced
public import HTProof.Universal.IntrinsicLaman

/-!
# Induced graphs, and the connectedness of graphs with the counting conditions

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

Let `C` be a set of vertices of a graph with bulk and defect edges. In the induced graph
`G.induced C` the vertices on the defect are `innerMarks D C`, and the defect edges are
`innerSpecies G E C`: those of `G` which join two vertices in `C`.

* `tau_inner`: the exponent `τ` of a set of vertices is the same in the induced graph and in `G`.
* `inner_laman`: let `τ(Γ[S]) ≥ 0` for all `S` such that `Γ[S]` has an edge, and let the defect
  edges be all edges between vertices on the defect. If `τ(Γ[C]) = 0`, the induced graph satisfies
  the counting conditions `Laman` of a tight graph.
* `Laman.connected`: a graph with these conditions in which every vertex has an edge is connected.
* `Laman.full`, `Laman.connected_of_edge`: if the defect has positive dimension and the graph has an
  edge, then every vertex has an edge, because otherwise the exponent of the set of the other
  vertices would be negative. So the graph is connected.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} {D A C : Finset (Fin n)} {G : Graph n m}
  {E : Finset (Fin m)}

/-- The defect edges of the graph induced on `C`: those edges of the induced graph which belong to
the set `E` of the defect edges of `G`. -/
def innerSpecies (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n)) :=
  Finset.univ.filter fun i => (G.innerEdge C i).val ∈ E

/-- If the defect edges are all edges between vertices on the defect, the same holds for the induced
graph. -/
theorem inner_species (he : E = G.edgeSet D) :
    innerSpecies G E C = (G.induced C).edgeSet (innerMarks D C) := by
  subst E
  ext i
  simp only [innerSpecies,Finset.mem_filter,Finset.mem_univ,true_and,mem_edgeSet,innerMarks,
    induced,OrderIso.apply_symm_apply]

/-- The exponent `τ` of a set `C` of vertices does not increase if vertices without edges in `Γ[C]`
are left out. -/
theorem shrink_tau (ha : A ⊆ C) (he : G.edgeSet A = G.edgeSet C) :
    tau D G E A h t r s ≤ tau D G E C h t r s := by
  rw [tau,tau,he]
  exact add_le_add_left (Defect.shrink_tau ha he) _

/-- Let `G` satisfy the inequalities `Sparse`. If `τ(Γ[C]) = 0` and `Γ[C]` has an edge, then the set
of the ends of the edges of `Γ[C]` has the same edges, and its exponent is zero too. -/
theorem ends_tight (hs : Sparse D G E h t r s) (ht : tau D G E C h t r s = 0)
    (he : (G.edgeSet C).Nonempty) :
    G.edgeSet (ends G (G.edgeSet C)) = G.edgeSet C ∧
    tau D G E (ends G (G.edgeSet C)) h t r s = 0 := by
  have h := ends_le.mpr (Finset.Subset.refl (G.edgeSet C))
  have h' := (G.edgeSet_mono h).antisymm (ends_le.mp (Finset.Subset.refl _))
  refine ⟨h',le_antisymm ((shrink_tau h h').trans ht.le) (hs _ ?_)⟩
  rw [← edgeSet_card,h']
  exact Finset.card_pos.mpr he

/-- The number of the defect edges between the vertices of a set `U` is the same in the induced
graph and in `G`. -/
theorem inner_count (U : Finset (Fin C.card)) :
    ((G.induced C).edgeSet U ∩ innerSpecies G E C).card =
      (G.edgeSet (liftSet C U) ∩ E).card := by
  let D := U.image fun i => (innerVertex C i).val
  have hsub : D ⊆ C := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (innerVertex C i).prop
  have hm (v : ↥C) : v.val ∈ D ↔ (innerVertex C).symm v ∈ U := by
    unfold D
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, he⟩
      rw [← show innerVertex C i = v from Subtype.ext he, OrderIso.symm_apply_apply]
      exact hi
    · intro h
      exact ⟨_, h, by simp⟩
  have he (i) : i ∈ (G.induced C).edgeSet U ↔ (G.innerEdge C i).val ∈ G.edgeSet D := by
    rw [mem_edgeSet, mem_edgeSet]
    let w := (G.innerEdge C i).val
    have hw := (G.mem_edgeSet C w).mp (G.innerEdge C i).prop
    exact and_congr (hm ⟨_, hw.1⟩).symm (hm ⟨_, hw.2⟩).symm
  refine Finset.card_bij (fun i _ => (G.innerEdge C i).val) ?_
    (fun _ _ _ _ h => (G.innerEdge C).injective (Subtype.ext h)) ?_
  · intro i hi
    obtain ⟨hu,hi⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_inter.mpr ⟨(he i).mp hu,(Finset.mem_filter.mp hi).2⟩
  · intro e he'
    obtain ⟨hv,hi⟩ := Finset.mem_inter.mp he'
    obtain ⟨i, h⟩ := (G.innerEdge C).surjective ⟨e, G.edgeSet_mono hsub hv⟩
    have h' : (G.innerEdge C i).val = e := congrArg Subtype.val h
    exact ⟨i,Finset.mem_inter.mpr ⟨(he i).mpr (h'.symm ▸ hv),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'.symm ▸ hi⟩⟩,h'⟩

/-- **The exponent `τ` of a set of vertices is the same in the induced graph and in `G`.** Here
`liftSet C U` is the set `U` as a set of vertices of `G`. -/
theorem tau_inner (U : Finset (Fin C.card)) :
    tau (innerMarks D C) (G.induced C) (innerSpecies G E C) U h t r s =
      tau D G E (liftSet C U) h t r s := by
  rw [tau,tau,Defect.tau_inner,inner_count]

/-- If `G` satisfies the inequalities `Sparse`, the defect edges are all edges between vertices on
the defect, and `τ(Γ[C]) = 0`, then the graph induced on `C` satisfies the counting conditions of a
tight graph. -/
theorem inner_laman (he : E = G.edgeSet D) (hs : Sparse D G E h t r s) (ht : tau D G E C h t r s = 0) :
    Laman (innerMarks D C) (G.induced C) (innerSpecies G E C) h t r s := by
  refine ⟨?_,inner_species he,?_⟩
  · rwa [tau_inner,liftSet_top]
  intro U hu
  rw [tau_inner]
  apply hs
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos hu
  have he := ((G.induced C).mem_edgeList U i).mp hi
  refine List.length_pos_of_mem (a := (G.innerEdge C i).val) ((G.mem_edgeList _ _).mpr ?_)
  exact ⟨Finset.mem_image.mpr ⟨_,he.1,by simp [induced]⟩,
    Finset.mem_image.mpr ⟨_,he.2,by simp [induced]⟩⟩

/-- A graph with the counting conditions of a tight graph in which every vertex has an edge is
connected. -/
theorem Laman.connected (hl : Laman D G E h t r s) (hf : Full G) : G.Connected := by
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
      (hb : ∀ e, G.src e ∈ B ↔ G.tgt e ∈ B) : 0 ≤ tau D G E B h t r s := by
    apply hl.2.2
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
  have hi : (G.edgeSet Finset.univ ∩ E).card =
      (G.edgeSet A ∩ E).card + (G.edgeSet Aᶜ ∩ E).card := by
    rw [← hcut,Finset.union_inter_distrib_right,Finset.card_union_of_disjoint
      (hdis.mono Finset.inter_subset_left Finset.inter_subset_left)]
  have h0 := hl.1
  simp only [tau,Defect.tau,Graph.tau,← edgeSet_card,loss,Finset.univ_inter] at h0 h1 h2
  rw [hcount,hncard,hi] at h0
  zify at hm
  push_cast at h0 h1 h2
  nlinarith

variable (hl : Laman D G E h t r s) (hd : 0 < h+t) (hm : 0 < m)

include hl hd hm

/-- **If a graph with an edge satisfies the counting conditions of a tight graph, then every vertex
has an edge**, provided the defect has positive dimension. -/
theorem Laman.full : Full G := by
  intro u
  by_contra hu
  push Not at hu
  let A : Finset (Fin n) := Finset.univ.erase u
  have h1 : G.edgeSet A = G.edgeSet Finset.univ := by
    ext e
    simp only [mem_edgeSet, A, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
    exact hu e
  have h2 : 0 ≤ tau D G E A h t r s := by
    refine hl.2.2 A (List.length_pos_of_mem (a := ⟨0, hm⟩) ((G.mem_edgeList _ _).mpr ?_))
    exact (G.mem_edgeSet _ _).mp (h1 ▸ (G.mem_edgeSet _ _).mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _⟩)
  have h3 : A.card + 1 = (Finset.univ : Finset (Fin n)).card :=
    Finset.card_erase_add_one (Finset.mem_univ u)
  have h4 : D.card ≤ (A ∩ D).card + 1 := by
    rw [show A ∩ D = D.erase u by ext; simp [A]]
    exact Nat.sub_le_iff_le_add.mp Finset.pred_card_le_card_erase
  have h5 := Nat.mul_le_mul_right (r+s) (show D.card - 1 ≤ ((A ∩ D).card - 1) + 1 by omega)
  have h0 := hl.1
  simp only [tau, Defect.tau, Graph.tau, ← edgeSet_card, loss, Finset.univ_inter, h1, ← h3]
    at h0 h2
  zify at h5 hd
  push_cast at h0 h2
  nlinarith

/-- **A graph with an edge which satisfies the counting conditions of a tight graph is connected**,
if the defect has positive dimension. -/
theorem Laman.connected_of_edge : G.Connected := hl.connected (hl.full hd hm)

end HTProof.Graph.Defect.Intrinsic
end
