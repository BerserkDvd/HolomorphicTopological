module

public import HTProof.Fields.PairMatching

/-!
# The matchings of a word and its first letter

Layer F: combinatorics for Wick's theorem. In a matching of the
letters of a word the first letter is free, or it is paired with another letter `j`. So **a sum over
all matchings is a sum over the matchings of the remaining letters, and a sum over `j` and the
matchings of the letters without the first one and `j`** (`sum_matchings`).

The pairs of a matching and its free letters are numbered in their order. For the two kinds of
matchings these lists are given in terms of the lists for the smaller matching:

* if the first letter is free, the pairs are the same, and the first letter is the first free letter
  (`label_extend`, `freeLabel_succ`);
* if it is paired with `j`, this pair is the first one, and the free letters are the same
  (`label_add`, `freeLabel_add`, `rank_first`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Subword

open Koszul
open scoped Classical

variable {l n k : ℕ}

section Lists

variable {w : Fin l → Fin (n+1)}

/-- The list of the pairs of a matching, in lexicographic order. -/
theorem mem_label (p : Matching w) (e : Edge l) : e ∈ List.ofFn (label p) ↔ e ∈ p.val := by
  rw [List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ label_mem p i, label_surj p e⟩

/-- The list of the free letters, in their order. -/
theorem mem_freeLabel (p : Matching w) (i : Fin l) :
    i ∈ List.ofFn (freeLabel p) ↔ i ∈ unused p := by
  rw [List.mem_ofFn]
  exact ⟨fun ⟨j, hj⟩ => hj ▸ freeLabel_mem p j, freeLabel_surj p⟩

theorem label_pairwise (p : Matching w) : (List.ofFn (label p)).Pairwise (· < ·) :=
  List.pairwise_ofFn.mpr fun _ _ h => (label p).strictMono h

theorem freeLabel_pairwise (p : Matching w) : (List.ofFn (freeLabel p)).Pairwise (· < ·) :=
  List.pairwise_ofFn.mpr fun _ _ h => (freeLabel p).strictMono h

variable (e : Fin k ↪o Fin l) (q : Matching (w ∘ e))

/-- The pairs of a matching of a subword, considered as a matching of the word. -/
theorem label_extend :
    List.ofFn (label (extend e q)) = (List.ofFn (label q)).map (embedEdge e) := by
  refine List.Pairwise.eq_of_mem_iff (label_pairwise _) ?_ fun a => ?_
  · exact List.pairwise_map.mpr ((label_pairwise q).imp fun h => (embedEdge e).strictMono h)
  · rw [mem_label, List.mem_map]
    simp only [mem_label]
    exact Finset.mem_map

variable {e} {f : Edge l} (hf : NewPair w e f)

/-- The pairs of a matching with an additional pair `f`, which is smaller than all others. -/
theorem label_add (h : ∀ a, f < embedEdge e a) :
    List.ofFn (label (hf.add q)) = f :: (List.ofFn (label q)).map (embedEdge e) := by
  refine List.Pairwise.eq_of_mem_iff (label_pairwise _)
    (List.pairwise_cons.mpr ⟨fun a ha => ?_, ?_⟩) fun a => ?_
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact h b
  · exact List.pairwise_map.mpr ((label_pairwise q).imp fun h => (embedEdge e).strictMono h)
  · rw [mem_label, List.mem_cons, List.mem_map]
    simp only [mem_label]
    exact Finset.mem_insert.trans (or_congr Iff.rfl Finset.mem_map)

/-- The free letters of a matching with an additional pair `f`, if all letters outside of the
subword are in `f`. -/
theorem freeLabel_add (h : ∀ i, (∀ j, e j ≠ i) → i ∈ ends f) :
    List.ofFn (freeLabel (hf.add q)) = (List.ofFn (freeLabel q)).map e := by
  refine List.Pairwise.eq_of_mem_iff (freeLabel_pairwise _) ?_ fun a => ?_
  · exact List.pairwise_map.mpr ((freeLabel_pairwise q).imp fun h => e.strictMono h)
  · rw [mem_freeLabel, List.mem_map]
    simp only [mem_freeLabel]
    constructor
    · intro ha
      by_cases hn : ∃ j, e j = a
      · obtain ⟨j, rfl⟩ := hn
        exact ⟨j, ((hf.contains_add q).free_iff j).mp ha, rfl⟩
      · exact (hf.add_unused q (h a fun j hj => hn ⟨j, hj⟩) ha).elim
    · rintro ⟨j, hj, rfl⟩
      exact (hf.contains_add q).free j hj

/-- If the first letter is free, it is the first of the free letters. -/
theorem freeLabel_succ {w : Fin (l+1) → Fin (n+1)} (q : Matching (w ∘ Fin.succOrderEmb l)) :
    List.ofFn (freeLabel (extend (Fin.succOrderEmb l) q)) =
      0 :: (List.ofFn (freeLabel q)).map Fin.succ := by
  refine List.Pairwise.eq_of_mem_iff (freeLabel_pairwise _)
    (List.pairwise_cons.mpr ⟨fun a ha => ?_, ?_⟩) fun a => ?_
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact Fin.succ_pos b
  · exact List.pairwise_map.mpr ((freeLabel_pairwise q).imp fun h => Fin.succ_lt_succ_iff.mpr h)
  · rw [mem_freeLabel, List.mem_cons, List.mem_map]
    simp only [mem_freeLabel]
    refine Fin.cases ?_ (fun a => ?_) a
    · exact iff_of_true (extend_unused_new _ q fun j hj => Fin.succ_ne_zero j hj) (.inl rfl)
    · refine (extend_unused (Fin.succOrderEmb l) q a).trans ⟨fun h => .inr ⟨a, h, rfl⟩, ?_⟩
      rintro (h | ⟨b, hb, h⟩)
      · exact (Fin.succ_ne_zero a h).elim
      · rwa [← Fin.succ_injective _ h]

end Lists

section First

/-- The free letters have the last rank. -/
theorem rank_free {w : Fin l → Fin (n+1)} (p : Matching w) {i : Fin l} (hi : i ∈ unused p) :
    rankOf p i = Fin.last _ := by
  obtain ⟨j, rfl⟩ := freeLabel_surj p hi
  rw [rankOf, show places p (freeLabel p j) = .inr (.inr j) from
    (places p).apply_symm_apply (.inr (.inr j))]
  rfl

/-- The word without the first letter and the letter `j`. -/
def skipPair (j : Fin (k+1)) : Fin k ↪o Fin (k+2) :=
  (Fin.succAboveOrderEmb j).trans (Fin.succOrderEmb _)

theorem skipPair_apply (j : Fin (k+1)) (i : Fin k) : skipPair j i = (j.succAbove i).succ := rfl

variable {w : Fin (k+2) → Fin (n+1)} {j : Fin (k+1)}

/-- The first letter and the letter `j` as a new pair. -/
theorem firstPair (h : w 0 ≠ w j.succ) : NewPair w (skipPair j) (toLex (0, j.succ)) := by
  refine ⟨Fin.succ_pos j, h, fun i hi i' hi' => ?_⟩
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact Fin.succ_ne_zero _ hi'
  · exact Fin.succAbove_ne j i' (Fin.succ_injective _ (hi'.trans (Finset.mem_singleton.mp hi)))

/-- Only the first letter and the letter `j` are left out. -/
theorem skipPair_new (i : Fin (k+2)) (hi : ∀ i', skipPair j i' ≠ i) :
    i ∈ ends (toLex ((0 : Fin (k+2)), j.succ)) := by
  refine Finset.mem_insert.mpr ?_
  rw [Finset.mem_singleton]
  revert hi
  refine Fin.cases (fun _ => .inl rfl) (fun i hi => .inr ?_) i
  by_contra h
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (fun h' : i = j => h (congrArg Fin.succ h'))
  exact hi i' (congrArg Fin.succ hi')

/-- The pair of the first letter comes before all pairs of the other letters. -/
theorem firstPair_lt (a : Edge k) : toLex ((0 : Fin (k+2)), j.succ) < embedEdge (skipPair j) a :=
  Prod.Lex.lt_iff.mpr (.inl (Fin.succ_pos _))

variable (hf : NewPair w (skipPair j) (toLex (0, j.succ))) (q : Matching (w ∘ skipPair j))

/-- The letters in the pair of the first letter have the smallest rank. -/
theorem rank_first (i : Fin (k+2)) : (rankOf (hf.add q) i).val = 0 ↔
    i ∈ ends (toLex ((0 : Fin (k+2)), j.succ)) := by
  have h1 : 0 < (hf.add q).val.card := by rw [hf.add_card]; exact Nat.succ_pos _
  have h2 : label (hf.add q) ⟨0, h1⟩ = toLex (0, j.succ) := by
    have h3 := congrArg (fun L => L[0]?) (label_add q hf firstPair_lt)
    simpa [h1] using h3
  have h3 := rank_fibre (hf.add q) ⟨0, h1⟩ i
  rw [h2, Fin.ext_iff] at h3
  exact h3

/-- **A sum over the matchings of a word with at least two letters.** The first letter is free, or
it is paired with a letter `j` at another vertex. -/
theorem sum_matchings {M : Type} [AddCommMonoid M] (T : Matching w → M) :
    ∑ p, T p = ∑ q : Matching (w ∘ Fin.succOrderEmb (k+1)), T (extend _ q) +
      ∑ j : {j : Fin (k+1) // w 0 ≠ w j.succ}, ∑ q : Matching (w ∘ skipPair j.1),
        T ((firstPair j.2).add q) := by
  rw [← Fintype.sum_sigma', ← Fintype.sum_sumElim]
  refine (Fintype.sum_bijective (Sum.elim (extend (Fin.succOrderEmb (k+1))) fun x :
    Σ j : {j : Fin (k+1) // w 0 ≠ w j.succ}, Matching (w ∘ skipPair j.1) =>
      (firstPair x.1.2).add x.2) ⟨?_, fun p => ?_⟩ _ _ fun x => by rcases x with x | x <;> rfl).symm
  · -- the pair which contains the first letter
    have h1 (x : Σ j : {j : Fin (k+1) // w 0 ≠ w j.succ}, Matching (w ∘ skipPair j.1)) :
        toLex ((0 : Fin (k+2)), x.1.1.succ) ∈ ((firstPair x.1.2).add x.2).val :=
      Finset.mem_insert_self _ _
    refine (extend_injective _).sumElim (fun x y h => ?_) fun q x h => ?_
    · have h2 := h1 y
      rw [← show ((firstPair x.1.2).add x.2) = _ from h] at h2
      have h3 : x.1 = y.1 := by
        by_contra hn
        refine Finset.disjoint_left.mp (((firstPair x.1.2).add x.2).prop.unique _ (h1 x) _ h2
          fun h4 => hn ?_) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
        exact Subtype.ext (Fin.succ_injective _ (congrArg (fun e : Edge (k+2) => (ofLex e).2) h4))
      obtain ⟨j, q⟩ := x
      obtain ⟨j', q'⟩ := y
      obtain rfl : j = j' := h3
      exact congrArg _ ((firstPair j.2).add_injective h)
    · obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (h ▸ h1 x)
      exact Fin.succ_ne_zero _ (congrArg (fun e : Edge (k+2) => (ofLex e).1) ha)
  · by_cases h : ∃ e ∈ p.val, (0 : Fin (k+2)) ∈ ends e
    · obtain ⟨e, he, h0⟩ := h
      have h1 := p.prop.ordered e he
      have h2 : (ofLex e).1 = 0 := by
        rcases Finset.mem_insert.mp h0 with h | h
        · exact h.symm
        · rw [← Finset.mem_singleton.mp h] at h1
          exact (Fin.not_lt_zero _ h1).elim
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr (h2 ▸ h1).ne'
      have h3 : e = toLex (0, j.succ) := ofLex.injective (Prod.ext h2 hj.symm)
      have h4 := p.prop.separate e he
      rw [h2, ← hj] at h4
      obtain ⟨q, hq⟩ := (firstPair h4).add_surjective p (h3 ▸ he) fun a ha hne i hi => by
        by_contra hn
        have h5 := skipPair_new (j := j) i fun i' hi' => hn ⟨i', hi'⟩
        exact Finset.disjoint_left.mp (p.prop.unique a ha _ (h3 ▸ he) hne) hi h5
      exact ⟨.inr ⟨⟨j, h4⟩, q⟩, hq⟩
    · obtain ⟨q, hq⟩ := extend_surjective (Fin.succOrderEmb (k+1)) p fun a ha i hi => by
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr fun h0 : i = 0 => h ⟨a, ha, h0 ▸ hi⟩
        exact ⟨j, hj⟩
      exact ⟨.inl q, hq⟩

end First

end HTProof.Pairing.Subword
end
