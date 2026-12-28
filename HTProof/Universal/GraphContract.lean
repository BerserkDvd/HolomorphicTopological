module

public import HTProof.Universal.GraphLaman
public import HTProof.Universal.GraphTestLift

/-!
# Induced and contracted graphs on an arbitrary vertex set

Layer U, statement U8(d). Keep the original order on each set of edges
and on the surviving vertices. The contracted vertex comes last. No
choice of origin in the original graph is needed.
-/

@[expose] public section

namespace HTProof.Graph

variable {n m H T k : ℕ} (G : Graph n m) (C : Finset (Fin n))

abbrev edgeSet := (G.edgeList C).toFinset

@[simp] theorem mem_edgeSet (e) : e ∈ G.edgeSet C ↔ G.src e ∈ C ∧ G.tgt e ∈ C := by
  rw [edgeSet, List.mem_toFinset, mem_edgeList]

theorem edgeSet_card : (G.edgeSet C).card = (G.edgeList C).length :=
  List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)

theorem edgeSet_mono {C D : Finset (Fin n)} (h : C ⊆ D) : G.edgeSet C ⊆ G.edgeSet D := by
  intro e he
  rw [mem_edgeSet] at he ⊢
  exact ⟨h he.1, h he.2⟩

noncomputable def innerEdge := (G.edgeSet C).orderIsoOfFin rfl

noncomputable def outerEdge := (G.edgeSet C)ᶜ.orderIsoOfFin rfl

noncomputable def innerVertex := C.orderIsoOfFin rfl

noncomputable def outerVertex := Cᶜ.orderIsoOfFin rfl

/-- The induced graph, with the inherited order. -/
noncomputable def induced : Graph C.card (G.edgeSet C).card where
  src i := (innerVertex C).symm ⟨G.src (G.innerEdge C i),
    ((G.mem_edgeSet C _).mp (G.innerEdge C i).prop).1⟩
  tgt i := (innerVertex C).symm ⟨G.tgt (G.innerEdge C i),
    ((G.mem_edgeSet C _).mp (G.innerEdge C i).prop).2⟩
  src_ne_tgt _i h := G.src_ne_tgt _ (congrArg Subtype.val ((innerVertex C).symm.injective h))

/-- Project all vertices in C to the last vertex, keeping the others distinct. -/
noncomputable def collapse (v : Fin n) : Fin (Cᶜ.card + 1) :=
  if h : v ∈ C then Fin.last _ else
    ((outerVertex C).symm ⟨v, Finset.mem_compl.mpr h⟩).castSucc

@[simp] theorem collapse_last (v : Fin n) : collapse C v = Fin.last _ ↔ v ∈ C := by
  unfold collapse
  split <;> simp_all

@[simp] theorem collapse_outer (i : Fin Cᶜ.card) :
    collapse C (outerVertex C i) = i.castSucc := by
  simp [collapse, Finset.mem_compl.mp (outerVertex C i).prop]

theorem collapse_surjective (hc : C.Nonempty) : Function.Surjective (collapse C) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨v, hv⟩ := hc
    exact ⟨v, (collapse_last C _).mpr hv⟩
  | cast i => exact ⟨_, collapse_outer C i⟩

theorem collapse_eq {v w : Fin n} :
    collapse C v = collapse C w ↔ v = w ∨ (v ∈ C ∧ w ∈ C) := by
  by_cases hv : v ∈ C
  · rw [(collapse_last C v).mpr hv, eq_comm, collapse_last]
    exact ⟨fun h => Or.inr ⟨hv, h⟩, by rintro (rfl | h); exact hv; exact h.2⟩
  by_cases hw : w ∈ C
  · rw [(collapse_last C w).mpr hw, collapse_last]
    simp [hv, show v ≠ w from fun h => hv (h.symm ▸ hw)]
  simp [collapse, hv, hw, Subtype.ext_iff]

/-- The graph obtained by deleting all induced edges and collapsing C. -/
noncomputable def contract : Graph (Cᶜ.card + 1) (G.edgeSet C)ᶜ.card where
  src j := collapse C (G.src (G.outerEdge C j))
  tgt j := collapse C (G.tgt (G.outerEdge C j))
  src_ne_tgt j h := by
    rcases (collapse_eq C).mp h with h' | h'
    · exact G.src_ne_tgt _ h'
    · exact Finset.mem_compl.mp (G.outerEdge C j).prop ((G.mem_edgeSet C _).mpr h')

theorem connected_contract (hG : G.Connected) (hc : C.Nonempty) : (G.contract C).Connected := by
  intro i j
  obtain ⟨v, rfl⟩ := collapse_surjective C hc i
  obtain ⟨w, rfl⟩ := collapse_surjective C hc j
  have hadj {x y} (h : G.Adj x y) :
      Relation.ReflTransGen (G.contract C).Adj (collapse C x) (collapse C y) := by
    obtain ⟨e, he⟩ := h
    by_cases hi : e ∈ G.edgeSet C
    · have hh := (G.mem_edgeSet C e).mp hi
      have hxy : collapse C x = collapse C y := by
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> apply (collapse_eq C).mpr <;> exact Or.inr (by tauto)
      rw [hxy]
    · obtain ⟨l, hl⟩ := (G.outerEdge C).surjective ⟨e, Finset.mem_compl.mpr hi⟩
      have hl' : (G.outerEdge C l).val = e := congrArg Subtype.val hl
      refine .single ⟨l, ?_⟩
      simp only [contract, hl']
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have h := hG v w
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (hadj h)

/-- Lift a set of quotient vertices back to the original graph. -/
noncomputable def expand (U : Finset (Fin (Cᶜ.card + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun v => collapse C v ∈ U

@[simp] theorem mem_expand (U : Finset (Fin (Cᶜ.card + 1))) (v) :
    v ∈ expand C U ↔ collapse C v ∈ U := by simp [expand]

theorem expand_image {D : Finset (Fin n)} (h : C ⊆ D) :
    expand C (D.image (collapse C)) = D := by
  ext v
  rw [mem_expand, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, h'⟩
    rcases (collapse_eq C).mp h' with rfl | hh
    · exact hw
    · exact h hh.2
  · exact fun hv => ⟨v, hv, rfl⟩

theorem subset_expand {U : Finset (Fin (Cᶜ.card + 1))} (h : Fin.last _ ∈ U) :
    C ⊆ expand C U := by
  intro v hv
  rwa [mem_expand, (collapse_last C v).mpr hv]

theorem expand_card (U : Finset (Fin (Cᶜ.card + 1))) :
    (expand C U).card = (U.erase (Fin.last _)).card +
      if Fin.last _ ∈ U then C.card else 0 := by
  have h : ((expand C U) \ C).card = (U.erase (Fin.last _)).card := by
    refine Finset.card_bij (fun v _ => collapse C v) ?_ ?_ ?_
    · intro v hv
      simpa [Finset.mem_sdiff, and_comm] using hv
    · intro v hv w hw hvw
      exact ((collapse_eq C).mp hvw).resolve_right fun hh => (Finset.mem_sdiff.mp hv).2 hh.1
    · intro j hj
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨outerVertex C i, Finset.mem_sdiff.mpr ⟨by simpa using hmem,
        Finset.mem_compl.mp (outerVertex C i).prop⟩, collapse_outer C i⟩
  rw [← h]
  split
  · rename_i hl
    exact (Finset.card_sdiff_add_card_eq_card (subset_expand C hl)).symm
  · rename_i hl
    have hdis : Disjoint (expand C U) C := by
      refine Finset.disjoint_left.mpr fun v hv hv' => hl ?_
      rwa [mem_expand, (collapse_last _ _).mpr hv'] at hv
    rw [Finset.sdiff_eq_self_of_disjoint hdis, add_zero]

theorem contract_edge_card (U : Finset (Fin (Cᶜ.card + 1))) :
    ((G.contract C).edgeSet U).card =
      (G.edgeSet (expand C U) \ G.edgeSet C).card := by
  refine Finset.card_bij (fun j _ => (G.outerEdge C j).val) ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_sdiff.mpr ⟨?_, Finset.mem_compl.mp (G.outerEdge C j).prop⟩
    rw [mem_edgeSet, mem_expand, mem_expand]
    exact ((G.contract C).mem_edgeSet U j).mp hj
  · intro i _ j _ h
    exact (G.outerEdge C).injective (Subtype.ext h)
  · intro e he
    obtain ⟨hmem, hne⟩ := Finset.mem_sdiff.mp he
    obtain ⟨j, hj⟩ := (G.outerEdge C).surjective ⟨e, Finset.mem_compl.mpr hne⟩
    have hj' : (G.outerEdge C j).val = e := congrArg Subtype.val hj
    refine ⟨j, ?_, hj'⟩
    simp only [mem_edgeSet, contract, hj', mem_expand] at hmem ⊢
    exact hmem

/-- The loss of one unit explains the negative power count after
contracting a proper tight subset of a tight induced graph. -/
theorem tau_contract_of_mem {U : Finset (Fin (Cᶜ.card + 1))} (hl : Fin.last _ ∈ U) :
    (G.contract C).tau H T U = G.tau H T (expand C U) - G.tau H T C - 1 := by
  have hc := G.edgeSet_mono (subset_expand C hl)
  have he := Finset.card_sdiff_add_card_eq_card hc
  rw [← G.contract_edge_card] at he
  have hv := expand_card C U
  rw [ite_eq_left hl] at hv
  have hu := Finset.card_erase_add_one hl
  unfold tau
  rw [← edgeSet_card, ← edgeSet_card, ← edgeSet_card, hv, ← he, ← hu]
  push_cast
  ring

theorem tau_contract_of_notMem {U : Finset (Fin (Cᶜ.card + 1))} (hl : Fin.last _ ∉ U) :
    (G.contract C).tau H T U = G.tau H T (expand C U) := by
  have hdis : Disjoint (G.edgeSet (expand C U)) (G.edgeSet C) := by
    refine Finset.disjoint_left.mpr fun e he he' => hl ?_
    have hv := ((G.mem_edgeSet _ _).mp he).1
    rwa [mem_expand, (collapse_last _ _).mpr (((G.mem_edgeSet _ _).mp he').1)] at hv
  unfold tau
  rw [← edgeSet_card, ← edgeSet_card, contract_edge_card,
    Finset.sdiff_eq_self_of_disjoint hdis, expand_card, ite_eq_right hl,
    Finset.erase_eq_of_notMem hl, add_zero]

/-- The Laman inequalities without the equality on the whole graph. -/
def Sparse (H T : ℕ) : Prop := ∀ D, 2 ≤ Finset.card D → 0 ≤ G.tau H T D

theorem contract_sparse_iff (hs : G.Sparse H T) (hC : 2 ≤ C.card) (hτ : G.tau H T C = 0) :
    (G.contract C).Sparse H T ↔ ∀ D, C ⊂ D → 0 < G.tau H T D := by
  constructor
  · intro hq D hD
    let U := D.image (collapse C)
    have hl : Fin.last _ ∈ U := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
      exact Finset.mem_image.mpr ⟨v, hD.1 hv, (collapse_last _ _).mpr hv⟩
    have hU : 2 ≤ U.card := by
      obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp hD.2
      exact Finset.one_lt_card.mpr ⟨collapse C v, Finset.mem_image_of_mem _ hv, _, hl,
        mt (collapse_last C v).mp hv'⟩
    have h := hq U hU
    rw [tau_contract_of_mem _ _ hl, expand_image _ hD.1, hτ] at h
    omega
  · intro hmax U hU
    by_cases hl : Fin.last _ ∈ U
    · have hv := expand_card C U
      rw [ite_eq_left hl] at hv
      have hu := Finset.card_erase_add_one hl
      have hsub : C ⊂ expand C U :=
        ⟨subset_expand C hl, fun h => by have := Finset.card_le_card h; omega⟩
      rw [tau_contract_of_mem _ _ hl, hτ]
      have := hmax _ hsub
      omega
    · rw [tau_contract_of_notMem _ _ hl]
      apply hs
      simpa [expand_card, hl] using hU

theorem tau_induced (U : Finset (Fin C.card)) :
    (G.induced C).tau H T U = G.tau H T (U.image fun i => (innerVertex C i).val) := by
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
  have hc : D.card = U.card := Finset.card_image_of_injective _ fun i j h =>
    (innerVertex C).injective (Subtype.ext h)
  have he (i) : i ∈ (G.induced C).edgeSet U ↔ (G.innerEdge C i).val ∈ G.edgeSet D := by
    rw [mem_edgeSet, mem_edgeSet]
    let w := (G.innerEdge C i).val
    have hw := (G.mem_edgeSet C w).mp (G.innerEdge C i).prop
    exact and_congr (hm ⟨_, hw.1⟩).symm (hm ⟨_, hw.2⟩).symm
  have hcard : ((G.induced C).edgeSet U).card = (G.edgeSet D).card := by
    refine Finset.card_bij (fun i _ => (G.innerEdge C i).val) (fun i => (he i).mp)
      (fun _ _ _ _ h => (G.innerEdge C).injective (Subtype.ext h)) ?_
    intro e he'
    obtain ⟨i, hi⟩ := (G.innerEdge C).surjective ⟨e, G.edgeSet_mono hsub he'⟩
    have hi' : (G.innerEdge C i).val = e := congrArg Subtype.val hi
    exact ⟨i, (he i).mpr (hi'.symm ▸ he'), hi'⟩
  unfold tau
  rw [← edgeSet_card, ← edgeSet_card, hcard, hc]

theorem tau_induced_univ :
    (G.induced C).tau H T Finset.univ = G.tau H T C := by
  rw [tau_induced]
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (innerVertex C i).prop
  · intro hv
    exact Finset.mem_image.mpr ⟨(innerVertex C).symm ⟨v, hv⟩, Finset.mem_univ _, by simp⟩

theorem laman_induced (hs : G.Sparse H T) (hτ : G.tau H T C = 0) :
    (G.induced C).Laman H T := by
  refine ⟨(G.tau_induced_univ C).trans hτ, fun U hU => ?_⟩
  rw [tau_induced]
  apply hs
  rwa [Finset.card_image_of_injective _ (fun i j h => (innerVertex C).injective (Subtype.ext h))]

theorem tau_singleton (v : Fin n) : G.tau H T {v} = -1 := by
  have h : G.edgeSet {v} = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    simp only [mem_edgeSet, Finset.mem_singleton] at he
    exact G.src_ne_tgt e (he.1.trans he.2.symm)
  rw [tau, ← edgeSet_card, h, Finset.card_empty, Finset.card_singleton]
  push_cast
  ring

theorem tau_submodular (hd : 0 < H + T) (D : Finset (Fin n)) :
    G.tau H T (C ∪ D) + G.tau H T (C ∩ D) ≤ G.tau H T C + G.tau H T D := by
  have hi : G.edgeSet (C ∩ D) = G.edgeSet C ∩ G.edgeSet D := by
    ext e
    simp only [mem_edgeSet, Finset.mem_inter, and_and_and_comm]
  have hu : G.edgeSet C ∪ G.edgeSet D ⊆ G.edgeSet (C ∪ D) :=
    Finset.union_subset (G.edgeSet_mono Finset.subset_union_left)
      (G.edgeSet_mono Finset.subset_union_right)
  have he : ((G.edgeSet C).card : ℤ) + (G.edgeSet D).card ≤
      (G.edgeSet (C ∪ D)).card + (G.edgeSet (C ∩ D)).card := by
    rw [hi]
    exact_mod_cast (Finset.card_union_add_card_inter (G.edgeSet C) (G.edgeSet D)).symm.le.trans
      (Nat.add_le_add_right (Finset.card_le_card hu) _)
  have hv : ((C ∪ D).card : ℤ) + (C ∩ D).card = C.card + D.card := by
    exact_mod_cast Finset.card_union_add_card_inter C D
  unfold tau
  simp only [← edgeSet_card]
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ ((H + T : ℕ) : ℤ) - 1 by omega),
    congrArg (fun z : ℤ => ((H + T : ℕ) : ℤ) * z) hv]

theorem sparse_on_induced (hi : (G.induced C).Sparse H T) {D : Finset (Fin n)}
    (hsub : D ⊆ C) (hD : 2 ≤ D.card) : 0 ≤ G.tau H T D := by
  let U := Finset.univ.filter fun i => (innerVertex C i).val ∈ D
  have hd : (U.image fun i => (innerVertex C i).val) = D := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    · intro hv
      refine Finset.mem_image.mpr ⟨(innerVertex C).symm ⟨v, hsub hv⟩, ?_, by simp⟩
      simp [U, hv]
  have h := hi U (hD.trans (hd ▸ Finset.card_image_le))
  rwa [tau_induced, hd] at h

theorem sparse_of_induced_contract (hd : 0 < H + T)
    (hi : (G.induced C).Sparse H T) (hq : (G.contract C).Sparse H T) : G.Sparse H T := by
  intro D hD
  by_cases hsub : D ⊆ C
  · exact G.sparse_on_induced C hi hsub hD
  obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp hsub
  by_cases h : (C ∩ D).Nonempty
  · have hlow : -1 ≤ G.tau H T (C ∩ D) := by
      by_cases h2 : 2 ≤ (C ∩ D).card
      · exact le_trans (by norm_num) (G.sparse_on_induced C hi Finset.inter_subset_left h2)
      have h1 := Finset.card_pos.mpr h
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show (C ∩ D).card = 1 by omega)
      rw [hw, tau_singleton]
    obtain ⟨w, hw⟩ := h
    have hw' := (Finset.mem_inter.mp hw).1
    let U := (C ∪ D).image (collapse C)
    have hl : Fin.last _ ∈ U :=
      Finset.mem_image.mpr ⟨w, Finset.mem_union_left _ hw', (collapse_last _ _).mpr hw'⟩
    have hU : 2 ≤ U.card := Finset.one_lt_card.mpr ⟨collapse C v,
      Finset.mem_image_of_mem _ (Finset.mem_union_right _ hv), _, hl, mt (collapse_last C _).mp hv'⟩
    have hh := hq U hU
    rw [tau_contract_of_mem _ _ hl, expand_image _ Finset.subset_union_left] at hh
    linarith [G.tau_submodular C hd D]
  · let U := D.image (collapse C)
    have hout (w) (hw : w ∈ D) : w ∉ C := fun hw' => h ⟨w, Finset.mem_inter.mpr ⟨hw', hw⟩⟩
    have hl : Fin.last _ ∉ U := by
      intro hm
      obtain ⟨w, hw, hwl⟩ := Finset.mem_image.mp hm
      exact hout _ hw ((collapse_last C w).mp hwl)
    have he : expand C U = D := by
      ext w
      rw [mem_expand]
      constructor
      · intro hm
        obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp hm
        have h' := ((collapse_eq C).mp hzw).resolve_right fun hzc => hout z hz hzc.1
        exact h' ▸ hz
      · exact fun hw => Finset.mem_image_of_mem _ hw
    have hc := expand_card C U
    rw [he, Finset.erase_eq_of_notMem hl, ite_eq_right hl, add_zero] at hc
    have hh := hq U (hD.trans_eq hc)
    rwa [tau_contract_of_notMem _ _ hl, he] at hh

/-- A nonempty tight edge set determines all its vertices. -/
theorem tight_subset (hs : G.Sparse H T) (hd : 0 < H + T) (ht : G.tau H T C = 0)
    (hne : (G.edgeSet C).Nonempty) {D : Finset (Fin n)} (he : G.edgeSet C ⊆ G.edgeSet D) :
    C ⊆ D := by
  have heq : G.edgeSet (C ∩ D) = G.edgeSet C := by
    refine Finset.Subset.antisymm (G.edgeSet_mono Finset.inter_subset_left) ?_
    intro e h
    have h' := he h
    simp only [mem_edgeSet, Finset.mem_inter] at h h' ⊢
    exact ⟨⟨h.1, h'.1⟩, h.2, h'.2⟩
  obtain ⟨e, he'⟩ := hne
  have hends := (G.mem_edgeSet _ e).mp (heq.symm ▸ he')
  have h2 : 2 ≤ (C ∩ D).card :=
    Finset.one_lt_card.mpr ⟨_, hends.1, _, hends.2, G.src_ne_tgt e⟩
  have h := hs _ h2
  unfold tau at h ht
  rw [← edgeSet_card, heq, edgeSet_card] at h
  have hc : C.card ≤ (C ∩ D).card := by
    by_contra! hlt
    have hlt' : ((C ∩ D).card : ℤ) < C.card := by exact_mod_cast hlt
    linarith [mul_lt_mul_of_pos_left hlt' (show 0 < ((H + T : ℕ) : ℤ) by omega)]
  exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc).symm.subset.trans
    Finset.inter_subset_right

/-- In a tight sparse graph with an edge there cannot be two connected
components. The edge hypothesis excludes the edgeless pair in d = 1. -/
theorem Laman.connected {G : Graph n m} (hl : G.Laman H T) (hd : 0 < H + T) (hm : 0 < m) :
    G.Connected := by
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
  have ht : G.tau H T A + G.tau H T Aᶜ + ((H + T : ℕ) : ℤ) + 1 = 0 := by
    rw [← hl.1]
    unfold tau
    rw [← edgeSet_card, ← edgeSet_card, ← edgeSet_card, hcount, hncard]
    push_cast
    ring
  have h1 (B : Finset (Fin n)) (hB : B.Nonempty) : -1 ≤ G.tau H T B := by
    by_cases h2 : 2 ≤ B.card
    · exact le_trans (by norm_num) (hl.2 B h2)
    have hpos := Finset.card_pos.mpr hB
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show B.card = 1 by omega)
    rw [hu, tau_singleton]
  have h2 (B : Finset (Fin n)) {e : Fin m} (hB : e ∈ G.edgeSet B) : 0 ≤ G.tau H T B := by
    have h := (G.mem_edgeSet _ _).mp hB
    exact hl.2 _ (Finset.one_lt_card.mpr ⟨_, h.1, _, h.2, G.src_ne_tgt e⟩)
  have hx : (⟨0, hm⟩ : Fin m) ∈ G.edgeSet A ∪ G.edgeSet Aᶜ := by
    rw [hcut, mem_edgeSet]
    simp
  rcases Finset.mem_union.mp hx with h | h
  · have := h2 A h
    have := h1 _ ⟨w, hw⟩
    omega
  · have := h2 Aᶜ h
    have := h1 _ ⟨v, hv⟩
    omega

end HTProof.Graph
