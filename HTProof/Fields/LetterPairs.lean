module

public import HTProof.Fields.IntrinsicColor
public import HTProof.Fields.MatchingLetters
public import HTProof.Fields.WickWeights

/-!
# The pairs of letters of a matching

Layer F, for statements D12, D13 and D21 of `SPEC.md`. The letters `i` and `j` are partners if they
form a pair of a matching (`Partners`). A letter has at most one partner (`Partners.unique`), and it
has one if it does not remain (`exists_partner`). Partners belong to different vertices
(`Partners.separate`). Consider words in the bulk and on a defect. If all pairs have a nonzero
pairing, then the partner of a letter of the bulk fields is a letter of the bulk fields, and the two
fields are paired (`Defect.Intrinsic.partners_pair`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Koszul Graph
open scoped Classical

section Letters

variable {n l : ℕ} {w : Fin l → Fin (n+1)} {p : Matching w} {i j i' j' : Fin l}

/-- The letters `i` and `j` form a pair of the matching. -/
def Partners (p : Matching w) (i j : Fin l) : Prop := toLex (i, j) ∈ p.val ∨ toLex (j, i) ∈ p.val

/-- The two letters of a pair have no order. -/
theorem Partners.symm (h : Partners p i j) : Partners p j i := Or.symm h

/-- The pair of the matching which consists of two partners. -/
theorem Partners.exists_pair (h : Partners p i j) :
    ∃ e ∈ p.val, ∀ k, k ∈ ends e ↔ k = i ∨ k = j := by
  rcases h with h | h
  · exact ⟨_, h, fun k => by simp [ends]⟩
  · exact ⟨_, h, fun k => by simp [ends, or_comm]⟩

/-- A letter has at most one partner. -/
theorem Partners.unique (h : Partners p i j) (h' : Partners p i j') : j = j' := by
  obtain ⟨e, he, h1⟩ := h.exists_pair
  obtain ⟨e', he', h2⟩ := h'.exists_pair
  obtain rfl : e = e' := by
    by_contra hne
    exact Finset.disjoint_left.mp (p.prop.unique e he e' he' hne) ((h1 i).mpr (.inl rfl))
      ((h2 i).mpr (.inl rfl))
  have h3 : i ≠ j := by
    rintro rfl
    rcases h with h | h <;> exact absurd rfl (p.prop.ordered _ h).ne
  exact (((h2 j).mp ((h1 j).mpr (.inr rfl))).resolve_left h3.symm)

/-- Partners belong to different vertices. -/
theorem Partners.separate (h : Partners p i j) : w i ≠ w j := by
  rcases h with h | h
  · exact p.prop.separate _ h
  · exact (p.prop.separate _ h).symm

/-- A letter which does not remain has a partner. -/
theorem exists_partner (h : i ∉ unused p) : ∃ j, Partners p i j := by
  simp only [unused, Finset.mem_filter, Finset.mem_univ, true_and] at h
  push Not at h
  obtain ⟨e, he, hi⟩ := h
  simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨_, .inl he⟩
  · exact ⟨_, .inr he⟩

/-- A letter with a partner does not remain. -/
theorem Partners.notMem_unused (h : Partners p i j) : i ∉ unused p := fun hi => by
  obtain ⟨e, he, h1⟩ := h.exists_pair
  exact (Finset.mem_filter.mp hi).2 e he ((h1 i).mpr (.inl rfl))

/-- Two partners in their order. -/
theorem Partners.mem_of_lt (h : Partners p i j) (hij : i < j) : toLex (i, j) ∈ p.val :=
  h.resolve_right fun h1 => (p.prop.ordered _ h1).not_gt hij

/-- A letter which remains is not in a pair. -/
theorem free_notMem (h : i ∈ unused p) (e : Fin p.val.card) : i ∉ ends (label p e) :=
  (Finset.mem_filter.mp h).2 _ (label_mem p e)

/-- Two different pairs have no common letter. -/
theorem label_unique {d e : Fin p.val.card} (h1 : i ∈ ends (label p d))
    (h2 : i ∈ ends (label p e)) : d = e := by
  rw [← rank_fibre] at h1 h2
  exact Fin.castSucc_injective _ (h1.symm.trans h2)

/-- The number of the pair with the letters `i` and `j`. -/
theorem exists_label (h : toLex (i, j) ∈ p.val) : ∃ e, label p e = toLex (i, j) ∧
    ∀ k, k ∈ ends (label p e) ↔ k = i ∨ k = j := by
  obtain ⟨e, he⟩ := label_surj p _ h
  refine ⟨e, he, fun k => ?_⟩
  rw [he, ends, Finset.mem_insert, Finset.mem_singleton]
  rfl

end Letters

namespace Defect.Intrinsic

variable {ι κ : Type} {h t r s n l : ℕ} {D : Finset (Fin (n+1))} {w : Fin l → Fin (n+1)}
  {a : Fin l → ι ⊕ κ} {p : Matching w} {i j : Fin l}

/-- If all pairs have a nonzero pairing, the partner of a letter of the bulk fields is a letter of
the bulk fields, and the two fields are paired. -/
theorem partners_pair {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
    (hp : ∀ e ∈ p.val, pair G A D w a e ≠ 0) (h1 : Partners p i j) {c : ι} (hi : a i = .inl c) :
    ∃ c', a j = .inl c' ∧ (G.pair c c' ≠ 0 ∨ G.pair c' c ≠ 0) := by
  rcases h1 with h1 | h1 <;> have h2 := hp _ h1 <;> unfold pair at h2 <;> split at h2
  · exact absurd rfl h2
  · rw [ofLex_toLex, hi] at h2
    rcases h3 : a j with c' | c' <;> simp only [h3] at h2
    · exact ⟨c', rfl, .inl h2⟩
    · exact absurd rfl h2
  · exact absurd rfl h2
  · rw [ofLex_toLex, hi] at h2
    rcases h3 : a j with c' | c' <;> simp only [h3] at h2
    · exact ⟨c', rfl, .inr h2⟩
    · exact absurd rfl h2

end Defect.Intrinsic
end HTProof.Pairing
end
