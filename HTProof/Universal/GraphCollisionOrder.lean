module

public import HTProof.Universal.GraphCollisionPerm
public import HTProof.Universal.GraphSplitTrace

/-!
# Ordering an arbitrary collision

Layer U, statement U8(d). Put the relative vertices first, then the
exterior vertices, then the largest vertex of the colliding set. The
two edge lists keep their original order. This realizes the induced and
contracted graphs by a split without changing any Schwinger label.
-/

@[expose] public section

namespace HTProof.Graph

variable {n m s r a H T : ℕ}

private theorem same_graph {F G : Graph n m} (hs : ∀ i, F.src i = G.src i)
    (ht : ∀ i, F.tgt i = G.tgt i) : F = G := by
  cases F
  cases G
  simp only [Graph.mk.injEq]
  exact ⟨funext hs, funext ht⟩

/-- Same numbering as the induced graph, with the sizes explicit. -/
noncomputable def inducedOfCard (G : Graph n m) (C : Finset (Fin n))
    (hc : C.card = s) (he : (G.edgeSet C).card = a) : Graph s a where
  src i := (C.orderIsoOfFin hc).symm ⟨G.src ((G.edgeSet C).orderIsoOfFin he i),
    ((G.mem_edgeSet C _).mp ((G.edgeSet C).orderIsoOfFin he i).prop).1⟩
  tgt i := (C.orderIsoOfFin hc).symm ⟨G.tgt ((G.edgeSet C).orderIsoOfFin he i),
    ((G.mem_edgeSet C _).mp ((G.edgeSet C).orderIsoOfFin he i).prop).2⟩
  src_ne_tgt _ h := G.src_ne_tgt _ (congrArg Subtype.val ((C.orderIsoOfFin hc).symm.injective h))

theorem inducedOfCard_laman (G : Graph n m) (C : Finset (Fin n))
    (hc : C.card = s) (he : (G.edgeSet C).card = a) (hl : (G.induced C).Laman H T) :
    (G.inducedOfCard C hc he).Laman H T := by
  subst s a
  exact hl

noncomputable def partitionEdges (E : Finset (Fin m)) (he : E.card = a) :
    Fin m ≃ Fin a ⊕ Fin Eᶜ.card :=
  (Equiv.ofBijective (Sum.elim (fun i => (E.orderIsoOfFin he i).val)
    (fun j => (Eᶜ.orderIsoOfFin rfl j).val)) (by
    constructor
    · rintro (i|i) (j|j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg _ ((E.orderIsoOfFin he).injective (Subtype.ext h))
      · exact False.elim (Finset.mem_compl.mp (Eᶜ.orderIsoOfFin rfl j).prop
          (h ▸ (E.orderIsoOfFin he i).prop))
      · exact False.elim (Finset.mem_compl.mp (Eᶜ.orderIsoOfFin rfl i).prop
          (h.symm ▸ (E.orderIsoOfFin he j).prop))
      · exact congrArg _ ((Eᶜ.orderIsoOfFin rfl).injective (Subtype.ext h))
    · intro i
      by_cases hi : i ∈ E
      · obtain ⟨j,hj⟩ := (E.orderIsoOfFin he).surjective ⟨i,hi⟩
        exact ⟨Sum.inl j, congrArg Subtype.val hj⟩
      · obtain ⟨j,hj⟩ := (Eᶜ.orderIsoOfFin rfl).surjective ⟨i,Finset.mem_compl.mpr hi⟩
        exact ⟨Sum.inr j, congrArg Subtype.val hj⟩)).symm

variable (C : Finset (Fin (n + 1))) (hc : C.card = s + 1)

noncomputable def partitionVertices : Fin n ≃ Fin s ⊕ Fin Cᶜ.card :=
  (finCongr (show n = s + Cᶜ.card from by
    have h := C.card_compl_add_card
    rw [Fintype.card_fin] at h
    omega)).trans finSumFinEquiv.symm

noncomputable def orderVertex (v : Fin (n + 1)) : Fin (n + 1) :=
  if h : v ∈ C then
    Fin.lastCases (Fin.last n)
      (fun i => ((partitionVertices C hc).symm (Sum.inl i)).castSucc)
      ((C.orderIsoOfFin hc).symm ⟨v, h⟩)
  else ((partitionVertices C hc).symm (Sum.inr ((outerVertex C).symm
    ⟨v, Finset.mem_compl.mpr h⟩))).castSucc

theorem inIdx_orderVertex (v : Fin (n + 1)) (hv : v ∈ C) :
    inIdx (partitionVertices C hc) (orderVertex C hc v) =
      (C.orderIsoOfFin hc).symm ⟨v, hv⟩ := by
  rw [orderVertex, dite_eq_left hv]
  generalize (C.orderIsoOfFin hc).symm ⟨v, hv⟩ = i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [inIdx_castSucc]

theorem outIdx_orderVertex (v : Fin (n + 1)) :
    outIdx (partitionVertices C hc) (orderVertex C hc v) = collapse C v := by
  by_cases hv : v ∈ C
  · rw [orderVertex, dite_eq_left hv, (collapse_last C v).mpr hv]
    generalize (C.orderIsoOfFin hc).symm ⟨v, hv⟩ = i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [outIdx_castSucc]
  · simp [orderVertex, hv, collapse, outIdx_castSucc]

noncomputable def vertexOrder : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (orderVertex C hc) (Finite.injective_iff_bijective.mp (by
    intro v w h
    have h' := congrArg (outIdx (partitionVertices C hc)) h
    rw [outIdx_orderVertex, outIdx_orderVertex] at h'
    rcases (collapse_eq C).mp h' with heq | ⟨hv,hw⟩
    · exact heq
    have hi := congrArg (inIdx (partitionVertices C hc)) h
    rw [inIdx_orderVertex C hc v hv, inIdx_orderVertex C hc w hw] at hi
    exact congrArg Subtype.val ((C.orderIsoOfFin hc).symm.injective hi)))

theorem collapse_vertexOrder (v : Fin (n + 1)) :
    outIdx (partitionVertices C hc) (vertexOrder C hc v) = collapse C v :=
  outIdx_orderVertex C hc v

variable (G : Graph (n + 1) m) (he : (G.edgeSet C).card = a)

noncomputable def collisionSplit :
    (G.permVertices (vertexOrder C hc)).Split s Cᶜ.card a (G.edgeSet C)ᶜ.card where
  vert := partitionVertices C hc
  edge := partitionEdges (G.edgeSet C) he
  inner_src i := by
    simp only [permVertices, Function.comp_apply, collapse_vertexOrder, collapse_last]
    exact ((G.mem_edgeSet C _).mp ((G.edgeSet C).orderIsoOfFin he i).prop).1
  inner_tgt i := by
    simp only [permVertices, Function.comp_apply, collapse_vertexOrder, collapse_last]
    exact ((G.mem_edgeSet C _).mp ((G.edgeSet C).orderIsoOfFin he i).prop).2
  outer_end j := by
    simp only [permVertices, Function.comp_apply, collapse_vertexOrder, collapse_last,
      ← mem_edgeSet]
    exact Finset.mem_compl.mp (G.outerEdge C j).prop

theorem collisionSplit_inner :
    (G.collisionSplit C hc he).inner = G.inducedOfCard C hc he := by
  refine same_graph (fun i => ?_) (fun i => ?_)
  · exact inIdx_orderVertex C hc _ (((G.mem_edgeSet C _).mp
      ((G.edgeSet C).orderIsoOfFin he i).prop).1)
  · exact inIdx_orderVertex C hc _ (((G.mem_edgeSet C _).mp
      ((G.edgeSet C).orderIsoOfFin he i).prop).2)

theorem collisionSplit_outer :
    (G.collisionSplit C hc he).outer = G.contract C := by
  refine same_graph (fun j => ?_) (fun j => ?_)
  · exact collapse_vertexOrder C hc (G.src (G.outerEdge C j))
  · exact collapse_vertexOrder C hc (G.tgt (G.outerEdge C j))

theorem collisionSplit_ein :
    StrictMono (G.collisionSplit C hc he).ein :=
  fun _ _ h => ((G.edgeSet C).orderIsoOfFin he).strictMono h

theorem collisionSplit_eout :
    StrictMono (G.collisionSplit C hc he).eout :=
  fun _ _ h => (G.outerEdge C).strictMono h

theorem collisionSplit_mem (i : Fin m) :
    i ∈ G.edgeSet C ↔ ∃ j, (G.collisionSplit C hc he).ein j = i := by
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := ((G.edgeSet C).orderIsoOfFin he).surjective ⟨i,hi⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  · rintro ⟨j,rfl⟩
    exact ((G.edgeSet C).orderIsoOfFin he j).prop

end HTProof.Graph
