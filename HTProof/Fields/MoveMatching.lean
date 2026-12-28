module

public import HTProof.Fields.ReorderJets
public import HTProof.Fields.WickBracket

/-!
# Moving letters within inputs

Layer F, statement F2. For consecutively numbered input words,
any permutation within the words preserves the orientations of
all possible pairs. Both induced permutations are constructed by
enumerating the image sets, without choices of edge multiplicities.
-/

@[expose] public section

namespace HTProof.Pairing

open MvPolynomial

variable {l n H T : ℕ} {w : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}

structure Within (w : Fin l → Fin (n+1)) (π : Equiv.Perm (Fin l)) : Prop where
  owner : ∀ i, w (π i) = w i
  across : ∀ i j, w i ≠ w j → (π i < π j ↔ i < j)

theorem within_of_monotone (hw : Monotone w) (hp : ∀ i, w (π i) = w i) :
    Within w π := by
  refine ⟨hp, fun i j hij => ?_⟩
  have h (a b) (h : w a ≠ w b) : a < b ↔ w a < w b :=
    ⟨fun h' => lt_of_le_of_ne (hw h'.le) h, fun h' => lt_of_not_ge fun h'' =>
      h'.not_ge (hw h'')⟩
  rw [h _ _ (show w (π i) ≠ w (π j) by rwa [hp, hp]), hp, hp, h _ _ hij]

theorem Within.symm (h : Within w π) : Within w π.symm := by
  have ho (i) : w (π.symm i) = w i := by simpa using (h.owner (π.symm i)).symm
  refine ⟨ho, fun i j hij => ?_⟩
  simpa using (h.across (π.symm i) (π.symm j) (by rwa [ho, ho])).symm

def onEdges (π : Equiv.Perm (Fin l)) : Equiv.Perm (Edge l) where
  toFun e := toLex (π (ofLex e).1, π (ofLex e).2)
  invFun e := toLex (π.symm (ofLex e).1, π.symm (ofLex e).2)
  left_inv e := by simp
  right_inv e := by simp

theorem mem_ends_move (e : Edge l) (i : Fin l) :
    π i ∈ ends (onEdges π e) ↔ i ∈ ends e := by
  simp [ends, onEdges]

def Within.move (h : Within w π) (p : Matching w) : Matching w := by
  refine ⟨p.val.map (onEdges π).toEmbedding, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    exact (h.across _ _ (p.prop.separate a ha)).mpr (p.prop.ordered a ha)
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    change w (π (ofLex a).1) ≠ w (π (ofLex a).2)
    rw [h.owner,h.owner]
    exact p.prop.separate a ha
  · intro e he f hf hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hf
    apply Finset.disjoint_left.mpr
    intro i
    obtain ⟨j,rfl⟩ := π.surjective i
    rw [Equiv.toEmbedding_apply, Equiv.toEmbedding_apply, mem_ends_move, mem_ends_move]
    exact fun hj => Finset.disjoint_left.mp (p.prop.unique a ha b hb (by rintro rfl; contradiction)) hj

theorem Within.mem_move (h : Within w π) (p : Matching w) (e : Edge l) :
    onEdges π e ∈ (h.move p).val ↔ e ∈ p.val := by
  simp [Within.move]

theorem Within.undo (h : Within w π) (p : Matching w) :
    h.symm.move (h.move p) = p := by
  apply Subtype.ext
  ext e
  have he := h.symm.mem_move (h.move p) (onEdges π e)
  rw [h.mem_move] at he
  rw [show onEdges π.symm (onEdges π e) = e from (onEdges π).symm_apply_apply e] at he
  exact he

def Within.equiv (h : Within w π) : Equiv.Perm (Matching w) where
  toFun := h.move
  invFun := h.symm.move
  left_inv := h.undo
  right_inv := h.symm.undo

theorem Within.mem_free (h : Within w π) (p : Matching w) (i : Fin l) :
    π i ∈ unused (h.move p) ↔ i ∈ unused p := by
  simp only [unused, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ht e he
    exact fun hi => ht _ ((h.mem_move p e).mpr he) (mem_ends_move e i |>.mpr hi)
  · intro ht e he
    obtain ⟨a,rfl⟩ := (onEdges π).surjective e
    rw [mem_ends_move]
    exact ht a ((h.mem_move p a).mp he)

noncomputable def enumerate {α : Type} [LinearOrder α] (e : Equiv.Perm α)
    (s t : Finset α) (h : ∀ a, e a ∈ t ↔ a ∈ s) : Fin s.card ≃ Fin t.card :=
  (s.orderIsoOfFin rfl).toEquiv.trans
    ((e.subtypeEquiv (fun a => (h a).symm)).trans (t.orderIsoOfFin rfl).toEquiv.symm)

theorem enumerate_apply {α : Type} [LinearOrder α] (e : Equiv.Perm α)
    (s t : Finset α) (h : ∀ a, e a ∈ t ↔ a ∈ s) (i : Fin s.card) :
    t.orderEmbOfFin rfl (enumerate e s t h i) = e (s.orderEmbOfFin rfl i) := by
  exact congrArg Subtype.val ((t.orderIsoOfFin rfl).toEquiv.apply_symm_apply
    (⟨e (s.orderEmbOfFin rfl i), (h _).mpr (s.orderEmbOfFin_mem rfl i)⟩ : t))

namespace Within

variable (h : Within w π) (p : Matching w)

noncomputable def edges : Fin p.val.card ≃ Fin (h.move p).val.card :=
  enumerate (onEdges π) _ _ (h.mem_move p)

noncomputable def free : Fin (unused p).card ≃ Fin (unused (h.move p)).card :=
  enumerate π _ _ (h.mem_free p)

theorem edges_apply (i) : label (h.move p) (h.edges p i) = onEdges π (label p i) :=
  enumerate_apply _ _ _ (h.mem_move p) i

theorem free_apply (i) : freeLabel (h.move p) (h.free p i) = π (freeLabel p i) :=
  enumerate_apply _ _ _ (h.mem_free p) i

theorem move_position (i : Positions p) :
    position (h.move p) (moveSlots (h.edges p) (h.free p) i) = π (position p i) := by
  rcases i with j|j|j <;>
    simp [position, moveSlots, h.edges_apply, h.free_apply, onEdges]

theorem move_places (i : Fin l) :
    places (h.move p) (π i) = moveSlots (h.edges p) (h.free p) (places p i) := by
  apply (places (h.move p)).symm.injective
  rw [Equiv.symm_apply_apply, show (places (h.move p)).symm = position (h.move p) from rfl,
    h.move_position]
  exact congrArg π ((places p).symm_apply_apply i).symm

theorem move_arrange (P : Jets (Fin l) H) :
    arrange (h.move p) (rename (Prod.map π id) P) =
      rename (Prod.map (moveSlots (h.edges p) (h.free p)) id) (arrange p P) := by
  rw [arrange, arrange, rename_rename, rename_rename]
  congr 2
  funext i
  obtain ⟨j,a⟩ := i
  simp [h.move_places]

theorem move_jet (hd : 0 < H+T) (P : Jets (Fin l) H) :
    wickJet (h.move p) T (rename (Prod.map π id) P) =
      edgeOrder (h.edges p) (H+T) • rename (Prod.map (h.free p) id) (wickJet p T P) := by
  change applyI _ _ _ (arrange _ _) = _ • rename _ (applyI _ _ _ (arrange _ _))
  rw [h.move_arrange]
  refine applyI_move _ _ _ _ _ _ ?_ ?_ ?_ hd _
  · intro i
    simp [graph, h.edges_apply, onEdges, h.owner]
  · intro i
    simp [graph, h.edges_apply, onEdges, h.owner]
  · intro i
    simp [freeOwner, h.free_apply, h.owner]

end Within

end HTProof.Pairing
