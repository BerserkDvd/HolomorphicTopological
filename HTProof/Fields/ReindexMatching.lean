module

public import HTProof.Fields.MoveMatching
public import HTProof.Fields.OrientJets

/-!
# Arbitrary numbering of the letters of a Wick contraction

Layer F, statement F1. After an inner bracket is inserted at a
vertex, its letters can be interleaved with the exterior letters in
the original numbering. Restoring consecutive input words can both
reverse edges and change the order of the pairs.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph MvPolynomial

variable {l n H T : ℕ} {w w' : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}

def carry (π : Equiv.Perm (Fin l)) (e : Edge l) : Edge l :=
  let i := (ofLex e).1
  let j := (ofLex e).2
  if i < j ↔ π i < π j then toLex (π i,π j) else toLex (π j,π i)

theorem carry_inverse (π : Equiv.Perm (Fin l)) (e : Edge l) :
    carry π.symm (carry π e) = e := by
  obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective e
  rcases lt_trichotomy i j with h|h|h
  · rcases lt_or_gt_of_ne (π.injective.ne h.ne) with hh|hh <;>
      simp [carry,h,hh,h.not_gt,hh.not_gt]
  · simp [carry,h]
  · rcases lt_or_gt_of_ne (π.injective.ne h.ne) with hh|hh <;>
      simp [carry,h,hh,h.not_gt,hh.not_gt]

def transportEdge (π : Equiv.Perm (Fin l)) : Equiv.Perm (Edge l) where
  toFun := carry π
  invFun := carry π.symm
  left_inv := carry_inverse π
  right_inv := carry_inverse π.symm

theorem carry_ordered {e : Edge l} (he : (ofLex e).1 < (ofLex e).2) :
    transportEdge π e =
      if π (ofLex e).2 < π (ofLex e).1 then toLex (π (ofLex e).2,π (ofLex e).1)
      else toLex (π (ofLex e).1,π (ofLex e).2) := by
  rcases lt_or_gt_of_ne (π.injective.ne he.ne) with h|h <;>
    simp [transportEdge,carry,he,h,h.not_gt]

theorem ends_carry (e : Edge l) (i : Fin l) :
    π i ∈ ends (transportEdge π e) ↔ i ∈ ends e := by
  change π i ∈ ends (carry π e) ↔ _
  unfold carry
  dsimp only
  split <;> simp [ends,or_comm]

structure Reindex (w w' : Fin l → Fin (n+1)) (π : Equiv.Perm (Fin l)) : Prop where
  owner : ∀ i, w' (π i) = w i

namespace Reindex

variable (h : Reindex w w' π) (p : Matching w)

theorem symm (h : Reindex w w' π) : Reindex w' w π.symm :=
  ⟨fun i => by simpa using (h.owner (π.symm i)).symm⟩

def move (h : Reindex w w' π) (p : Matching w) : Matching w' := by
  refine ⟨p.val.map (transportEdge π).toEmbedding, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    have ho := p.prop.ordered a ha
    rw [Equiv.toEmbedding_apply, carry_ordered ho]
    rcases lt_or_gt_of_ne (π.injective.ne ho.ne) with hh|hh <;> simp [hh,hh.not_gt]
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    rw [Equiv.toEmbedding_apply, carry_ordered (p.prop.ordered a ha)]
    split <;> simp [h.owner,p.prop.separate a ha,(p.prop.separate a ha).symm]
  · intro e he f hf hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hf
    apply Finset.disjoint_left.mpr
    intro i
    obtain ⟨j,rfl⟩ := π.surjective i
    rw [Equiv.toEmbedding_apply, Equiv.toEmbedding_apply, ends_carry, ends_carry]
    exact fun hj => Finset.disjoint_left.mp (p.prop.unique a ha b hb (by rintro rfl; contradiction)) hj

theorem mem_move (e : Edge l) :
    transportEdge π e ∈ (h.move p).val ↔ e ∈ p.val := by
  simp [move]

theorem undo : h.symm.move (h.move p) = p := by
  apply Subtype.ext
  ext e
  have he := h.symm.mem_move (h.move p) (transportEdge π e)
  rw [h.mem_move, show transportEdge π.symm (transportEdge π e) = e from carry_inverse π e] at he
  exact he

def equiv (h : Reindex w w' π) : Matching w ≃ Matching w' where
  toFun := h.move
  invFun := h.symm.move
  left_inv := h.undo
  right_inv := h.symm.undo

theorem mem_free (i : Fin l) : π i ∈ unused (h.move p) ↔ i ∈ unused p := by
  simp only [unused, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ht e he
    exact fun hi => ht _ ((h.mem_move p e).mpr he) ((ends_carry e i).mpr hi)
  · intro ht e he
    obtain ⟨a,rfl⟩ := (transportEdge π).surjective e
    rw [ends_carry]
    exact ht a ((h.mem_move p a).mp he)

noncomputable def edges : Fin p.val.card ≃ Fin (h.move p).val.card :=
  enumerate (transportEdge π) _ _ (h.mem_move p)

noncomputable def free : Fin (unused p).card ≃ Fin (unused (h.move p)).card :=
  enumerate π _ _ (h.mem_free p)

theorem edges_apply (i) : label (h.move p) (h.edges p i) = transportEdge π (label p i) :=
  enumerate_apply _ _ _ (h.mem_move p) i

theorem free_apply (i) : freeLabel (h.move p) (h.free p i) = π (freeLabel p i) :=
  enumerate_apply _ _ _ (h.mem_free p) i

noncomputable def turned (π : Equiv.Perm (Fin l)) (p : Matching w) :=
  Finset.univ.filter fun i => π (ofLex (label p i)).2 < π (ofLex (label p i)).1

theorem oriented_edge (i) :
    label (h.move p) (h.edges p i) = if i ∈ turned π p then
      toLex (π (ofLex (label p i)).2,π (ofLex (label p i)).1)
      else toLex (π (ofLex (label p i)).1,π (ofLex (label p i)).2) := by
  rw [h.edges_apply,carry_ordered (p.prop.ordered _ (label_mem p i))]
  simp [turned]

theorem position_move (i : Positions p) :
    position (h.move p) (moveSlots (h.edges p) (h.free p) (swapEnds (turned π p) i)) =
      π (position p i) := by
  rcases i with j|j|j
  · by_cases hj : j ∈ turned π p <;> simp [position,moveSlots,swapEnds,h.oriented_edge,hj]
  · by_cases hj : j ∈ turned π p <;> simp [position,moveSlots,swapEnds,h.oriented_edge,hj]
  · simp [position,moveSlots,swapEnds,h.free_apply]

theorem places_move (i : Fin l) :
    places (h.move p) (π i) = moveSlots (h.edges p) (h.free p)
      (swapEnds (turned π p) (places p i)) := by
  apply (places (h.move p)).symm.injective
  rw [Equiv.symm_apply_apply, show (places (h.move p)).symm = position (h.move p) from rfl,
    h.position_move]
  exact congrArg π ((places p).symm_apply_apply i).symm

theorem arrange_move (P : Jets (Fin l) H) :
    arrange (h.move p) (rename (Prod.map π id) P) =
      rename (Prod.map (moveSlots (h.edges p) (h.free p)) id)
        (rename (Prod.map (swapEnds (turned π p)) id) (arrange p P)) := by
  rw [arrange, arrange, rename_rename, rename_rename, rename_rename]
  congr 2
  funext ⟨i,a⟩
  simp [h.places_move]

theorem jet_move (hd : 0 < H+T) (P : Jets (Fin l) H) :
    wickJet (h.move p) T (rename (Prod.map π id) P) =
      (edgeOrder (h.edges p) (H+T) * orientation (turned π p) (H+T)) •
        rename (Prod.map (h.free p) id) (wickJet p T P) := by
  have hs (i) : (graph (h.move p)).src (h.edges p i) =
      ((graph p).orient (turned π p)).src i := by
    by_cases hi : i ∈ turned π p <;> simp [graph, orient, h.oriented_edge, hi, h.owner]
  have ht (i) : (graph (h.move p)).tgt (h.edges p i) =
      ((graph p).orient (turned π p)).tgt i := by
    by_cases hi : i ∈ turned π p <;> simp [graph, orient, h.oriented_edge, hi, h.owner]
  have hr (i) : freeOwner (h.move p) (h.free p i) = freeOwner p i := by
    simp [freeOwner,h.free_apply,h.owner]
  change applyI _ _ _ (arrange _ _) = _ • rename _ (applyI _ _ _ (arrange _ _))
  rw [h.arrange_move, applyI_move _ _ _ _ _ _ hs ht hr hd, applyI_swap, map_smul, mul_smul]

end Reindex

end HTProof.Pairing
