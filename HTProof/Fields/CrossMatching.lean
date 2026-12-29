module

public import HTProof.Fields.MatchingLetters

/-!
# Matchings between two groups of letters

Layer F, for the vector field of statements D8, D12 and D13 of `SPEC.md`. Let the letters be listed
in two groups, first `x` and then `m` letters. An injective map `g` from the first group to the
second one gives the matching in which the letter `i` of the first group is paired with the letter
`g i` of the second one (`crossMatching`). For every `g` the pairs are ordered by their first
letters. Different maps give different matchings (`crossMatching_injective`), and every matching
with `x` pairs, all between the two groups, is of this form (`exists_cross`).

For a wall only those maps `g` matter for which no edge lies on the wall and no two edges join the
same vertices (`CrossAdmissible`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Graph
open scoped Classical

section Matching

variable {n x m y : ℕ}

/-- The pair of the letter `i` of the first group and the letter `g i` of the second group. -/
def crossPair (g : Fin x → Fin m) (i : Fin x) : Edge (x+m) :=
  toLex (Fin.castAdd m i, Fin.natAdd x (g i))

theorem crossPair_strictMono (g : Fin x → Fin m) : StrictMono (crossPair g) := fun _ _ hij =>
  Prod.Lex.toLex_lt_toLex.mpr (.inl hij)

theorem ends_cross (g : Fin x → Fin m) (i : Fin x) (k : Fin (x+m)) :
    k ∈ ends (crossPair g i) ↔ k = Fin.castAdd m i ∨ k = Fin.natAdd x (g i) := by
  rw [ends, Finset.mem_insert, Finset.mem_singleton]
  rfl

theorem castAdd_ne_natAdd (i : Fin x) (j : Fin m) : Fin.castAdd m i ≠ Fin.natAdd x j := fun h => by
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

variable {w : Fin (x+m) → Fin (n+1)} (g : Fin x → Fin m)

/-- The matching in which the letter `i` of the first group is paired with the letter `g i` of the
second group. -/
def crossMatching (hg : Function.Injective g)
    (hs : ∀ i, w (Fin.castAdd m i) ≠ w (Fin.natAdd x (g i))) : Matching w :=
  ⟨Finset.univ.map ⟨crossPair g, (crossPair_strictMono g).injective⟩, {
    ordered := fun e he => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp he
      exact Fin.lt_def.mpr (i.isLt.trans_le (Nat.le_add_right x _))
    separate := fun e he => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp he
      exact hs i
    unique := fun e he f hf hef => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hf
      have hij : i ≠ j := fun hij => hef (by rw [hij])
      refine Finset.disjoint_left.mpr fun k hi hj => ?_
      rcases (ends_cross g i k).mp hi with h1 | h1 <;> rcases (ends_cross g j k).mp hj with h2 | h2
      · exact hij (Fin.castAdd_injective _ _ (h1.symm.trans h2))
      · exact castAdd_ne_natAdd _ _ (h1.symm.trans h2)
      · exact castAdd_ne_natAdd _ _ (h2.symm.trans h1)
      · exact hij (hg (Fin.natAdd_injective _ _ (h1.symm.trans h2))) }⟩

theorem mem_cross {hg : Function.Injective g}
    {hs : ∀ i, w (Fin.castAdd m i) ≠ w (Fin.natAdd x (g i))} (e : Edge (x+m)) :
    e ∈ (crossMatching g hg hs).val ↔ ∃ i, crossPair g i = e := by
  simp [crossMatching]

theorem unused_cross {hg : Function.Injective g}
    {hs : ∀ i, w (Fin.castAdd m i) ≠ w (Fin.natAdd x (g i))} {f : Fin y → Fin m}
    (hf : ∀ j, (∃ i, f i = j) ↔ ∀ i, g i ≠ j) (k : Fin (x+m)) :
    k ∈ unused (crossMatching g hg hs) ↔ ∃ j, Fin.natAdd x (f j) = k := by
  rw [unused, Finset.mem_filter, and_iff_right (Finset.mem_univ k)]
  constructor
  · intro h
    revert h
    refine Fin.addCases (fun i h => ?_) (fun j h => ?_) k
    · exact absurd ((ends_cross g i _).mpr (.inl rfl)) (h _ ((mem_cross g _).mpr ⟨i, rfl⟩))
    · obtain ⟨i, rfl⟩ := (hf j).mpr fun i hi =>
        h _ ((mem_cross g _).mpr ⟨i, rfl⟩) ((ends_cross g i _).mpr (.inr (by rw [hi])))
      exact ⟨i, rfl⟩
  · rintro ⟨j, rfl⟩ e he
    obtain ⟨i, rfl⟩ := (mem_cross g _).mp he
    rw [ends_cross]
    rintro (h | h)
    · exact castAdd_ne_natAdd _ _ h.symm
    · exact (hf (f j)).mp ⟨j, rfl⟩ i (Fin.natAdd_injective _ _ h).symm

omit g in
/-- A matching in which every pair joins the two groups and which has `x` pairs is given by a map
`g`. -/
theorem exists_cross (p : Matching w) (hc : p.val.card = x)
    (hp : ∀ e ∈ p.val, (ofLex e).1.val < x ∧ x ≤ (ofLex e).2.val) :
    ∃ g : Fin x → Fin m, ∃ hg hs, p = crossMatching g hg hs := by
  have h1 (e : Edge (x+m)) (he : e ∈ p.val) :
      ∃ (i : Fin x) (j : Fin m), e = toLex (Fin.castAdd m i, Fin.natAdd x j) := by
    obtain ⟨h1, h2⟩ := hp e he
    refine ⟨⟨_, h1⟩, ⟨(ofLex e).2.val - x, by have := (ofLex e).2.isLt; omega⟩, ?_⟩
    refine ofLex_inj.mp (Prod.ext (Fin.ext rfl) (Fin.ext ?_))
    change (ofLex e).2.val = x + ((ofLex e).2.val - x)
    omega
  have h2 : p.val.image (fun e => (ofLex e).1) = Finset.univ.map (Fin.castAddEmb m) := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨i, j, rfl⟩ := h1 e he
      exact Finset.mem_map_of_mem (Fin.castAddEmb m) (Finset.mem_univ i)
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injOn, hc]
      intro e he f hf hef
      by_contra h3
      have h4 : (ofLex e).1 ∈ ends f := by
        rw [show (ofLex e).1 = (ofLex f).1 from hef]
        exact Finset.mem_insert_self _ _
      exact Finset.disjoint_left.mp (p.prop.unique e he f hf h3) (Finset.mem_insert_self _ _) h4
  have h3 (i : Fin x) : ∃ j : Fin m, toLex (Fin.castAdd m i, Fin.natAdd x j) ∈ p.val := by
    have h4 : Fin.castAdd m i ∈ p.val.image fun e => (ofLex e).1 := by
      rw [h2]
      exact Finset.mem_map_of_mem (Fin.castAddEmb m) (Finset.mem_univ i)
    obtain ⟨e, he, h5⟩ := Finset.mem_image.mp h4
    obtain ⟨i', j, rfl⟩ := h1 e he
    obtain rfl : i' = i := Fin.castAdd_injective _ _ h5
    exact ⟨j, he⟩
  choose g hg using h3
  have h4 : Function.Injective g := fun i j hij => by
    by_contra h5
    have h6 (i : Fin x) : Fin.natAdd x (g i) ∈ ends (crossPair g i) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h7 := h6 j
    rw [← hij] at h7
    exact Finset.disjoint_left.mp (p.prop.unique _ (hg i) _ (hg j) fun h8 => h5
      (Fin.castAdd_injective _ _ (congrArg (fun e => (ofLex e).1) h8))) (h6 i) h7
  refine ⟨g, h4, fun i => p.prop.separate _ (hg i), Subtype.ext (Finset.eq_of_subset_of_card_le
    (fun e he => ?_) ?_).symm⟩
  · obtain ⟨i, rfl⟩ := (mem_cross g e).mp he
    exact hg i
  · rw [hc]
    exact (Finset.card_map _).ge.trans' (by rw [Finset.card_univ, Fintype.card_fin])

omit g in
/-- Different maps give different matchings. -/
theorem crossMatching_injective {g g' : Fin x → Fin m} {hg hs hg' hs'}
    (h : crossMatching (w := w) g hg hs = crossMatching g' hg' hs') : g = g' := by
  funext i
  have h1 : crossPair g i ∈ (crossMatching (w := w) g' hg' hs').val :=
    h ▸ (mem_cross g _).mpr ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := (mem_cross g' _).mp h1
  have h2 := congrArg (fun e => (ofLex e).1) hj
  have h3 := congrArg (fun e => (ofLex e).2) hj
  obtain rfl : j = i := Fin.castAdd_injective _ _ h2
  exact (Fin.natAdd_injective _ _ h3).symm

end Matching

variable {n x m : ℕ}

/-- **The conditions on a map `g`** from the first group of letters to the second one. The function
`T` says which letters can be paired. The two ends of an edge are different and not both on the
wall. Two different edges do not have the same ends. -/
def CrossAdmissible (D : Finset (Fin (n+1))) (w : Fin (x+m) → Fin (n+1)) (T : Fin x → Fin m → Bool)
    (g : Fin x → Fin m) : Prop :=
  Function.Injective g ∧
    (∀ i, T i (g i) = true ∧ w (Fin.castAdd m i) ≠ w (Fin.natAdd x (g i)) ∧
      ¬(w (Fin.castAdd m i) ∈ D ∧ w (Fin.natAdd x (g i)) ∈ D)) ∧
    ∀ i j, i ≠ j →
      ¬(w (Fin.castAdd m i) = w (Fin.castAdd m j) ∧
        w (Fin.natAdd x (g i)) = w (Fin.natAdd x (g j))) ∧
      ¬(w (Fin.castAdd m i) = w (Fin.natAdd x (g j)) ∧
        w (Fin.natAdd x (g i)) = w (Fin.castAdd m j))

end HTProof.Pairing.Defect.Intrinsic
end
