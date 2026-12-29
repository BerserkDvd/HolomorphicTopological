module

public import HTProof.Fields.PlaneWaveBulk

/-!
# Matchings of a word with one more pair of letters

Layer F. Let `e` be
the embedding of a subword in a word, as in `PlaneWaveBulk.lean`. A matching `q` of the letters of
the subword gives two kinds of matchings of the word. `Subword.extend e q` has the same pairs, and
`NewPair.add` has one more pair `f` of letters outside of the subword.

Both matchings contain `q` (`Subword.Contains`). So the pairs and the free letters of `q` have
numbers in the larger matching (`Contains.edges`, `Contains.letters`). If the letters outside of the
subword are even, the signs of the two matchings agree (`Contains.signs_eq`).

The pairs of a matching are numbered in the lexicographic order of their letters. Hence the
additional pair can have any number (`NewPair.numbering_exists`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Subword

open Koszul
open scoped Classical

variable {n l k : ℕ} {w : Fin l → Fin (n+1)} {e : Fin k ↪o Fin l}

/-- The matching `p` of a word contains the matching `q` of a subword: the pairs of `q` are pairs of
`p`, and the free letters of `q` are free in `p`. -/
structure Contains (e : Fin k ↪o Fin l) (q : Matching (w ∘ e)) (p : Matching w) : Prop where
  pair : ∀ a ∈ q.val, embedEdge e a ∈ p.val
  free : ∀ j ∈ unused q, e j ∈ unused p

namespace Contains

variable {q : Matching (w ∘ e)} {p : Matching w} (h : Contains e q p)

/-- The numbers of the pairs of `q` among the pairs of `p`. -/
def edges : Fin q.val.card ↪o Fin p.val.card :=
  OrderEmbedding.ofStrictMono (fun i => (p.val.orderIsoOfFin rfl).symm
    ⟨embedEdge e (label q i), h.pair _ (label_mem q i)⟩) fun _ _ hij =>
      (p.val.orderIsoOfFin rfl).symm.strictMono
        ((embedEdge e).strictMono ((label q).strictMono hij))

theorem edges_label (i : Fin q.val.card) : label p (h.edges i) = embedEdge e (label q i) :=
  congrArg Subtype.val ((p.val.orderIsoOfFin rfl).apply_symm_apply _)

theorem graph_src (i : Fin q.val.card) : (graph p).src (h.edges i) = (graph q).src i :=
  congrArg (fun a : Edge l => w (ofLex a).1) (h.edges_label i)

theorem graph_tgt (i : Fin q.val.card) : (graph p).tgt (h.edges i) = (graph q).tgt i :=
  congrArg (fun a : Edge l => w (ofLex a).2) (h.edges_label i)

include h in
theorem free_iff (j : Fin k) : e j ∈ unused p ↔ j ∈ unused q := by
  refine ⟨fun hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha hi => ?_⟩, h.free j⟩
  exact (Finset.mem_filter.mp hj).2 _ (h.pair a ha) ((ends_embed e a j).mpr hi)

/-- The numbers of the free letters of `q` among the free letters of `p`. -/
def letters : Fin (unused q).card ↪o Fin (unused p).card :=
  OrderEmbedding.ofStrictMono (fun i => locate _ _ (h.free _ (freeLabel_mem q i))) fun _ _ hij => by
    apply (freeLabel p).lt_iff_lt.mp
    rw [locate_apply, locate_apply]
    exact e.strictMono ((freeLabel q).strictMono hij)

theorem letters_label (i : Fin (unused q).card) : freeLabel p (h.letters i) = e (freeLabel q i) :=
  locate_apply _ _ _

theorem places_old (j : Fin k) :
    places p (e j) = Sum.map h.edges (Sum.map h.edges h.letters) (places q j) := by
  apply (places p).symm.injective
  rw [Equiv.symm_apply_apply]
  obtain ⟨i, rfl⟩ := (places q).symm.surjective j
  rw [Equiv.apply_symm_apply]
  rcases i with i | i | i
  exacts [(congrArg (fun a : Edge l => (ofLex a).1) (h.edges_label i)).symm,
    (congrArg (fun a : Edge l => (ofLex a).2) (h.edges_label i)).symm, (h.letters_label i).symm]

include h in
theorem rank_lt (i j : Fin k) : rankOf p (e i) < rankOf p (e j) ↔ rankOf q i < rankOf q j := by
  unfold rankOf
  rw [h.places_old, h.places_old]
  rcases places q i with a | a | a <;> rcases places q j with b | b | b <;>
    simp [Fin.castSucc_lt_last, (Fin.le_last _).not_gt]

include h in
/-- If the letters outside of the subword are even, the two matchings have the same sign. -/
theorem signs_eq (s : Finset (Fin k)) :
    signs (s.map e.toEmbedding) (grouped w) (grouped (rankOf p)) =
      signs s (grouped (w ∘ e)) (grouped (rankOf q)) := by
  have he (i j : Fin k) : rankOf p (e i) = rankOf p (e j) ↔ rankOf q i = rankOf q j := by
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, ← not_lt, ← not_lt, h.rank_lt, h.rank_lt]
  rw [signs, signs]
  simp only [Finset.prod_map, RelEmbedding.coe_toEmbedding, grouped, h.rank_lt, he, e.lt_iff_lt,
    Function.comp_apply]

end Contains

theorem contains_extend (q : Matching (w ∘ e)) : Contains e q (extend e q) :=
  ⟨fun _ ha => Finset.mem_map_of_mem _ ha, fun j hj => (extend_unused e q j).mpr hj⟩

/-- `f` is a pair of letters outside of the subword, at different vertices. The first letter comes
first in the word. -/
structure NewPair (w : Fin l → Fin (n+1)) (e : Fin k ↪o Fin l) (f : Edge l) : Prop where
  lt : (ofLex f).1 < (ofLex f).2
  ne : w (ofLex f).1 ≠ w (ofLex f).2
  new : ∀ i ∈ ends f, ∀ j, e j ≠ i

namespace NewPair

variable {f : Edge l} (hf : NewPair w e f) (q : Matching (w ∘ e))

include hf in
theorem disjoint {a : Edge l} (ha : a ∈ (extend e q).val) : Disjoint (ends f) (ends a) := by
  obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨j, _, hj⟩ := ends_preimage e b hj
  exact hf.new i hi j hj

include hf in
theorem notMem : f ∉ (extend e q).val := fun h =>
  Finset.disjoint_left.mp (hf.disjoint q h) (show (ofLex f).1 ∈ ends f by simp [ends])
    (by simp [ends])

/-- The pairs of the matching `q` of the subword and the additional pair `f`. -/
def add : Matching w :=
  ⟨insert f (extend e q).val, by
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · rcases Finset.mem_insert.mp ha with rfl | h
      exacts [hf.lt, (extend e q).prop.ordered a h]
    · rcases Finset.mem_insert.mp ha with rfl | h
      exacts [hf.ne, (extend e q).prop.separate a h]
    · rcases Finset.mem_insert.mp ha with rfl | h <;> rcases Finset.mem_insert.mp hb with rfl | h'
      exacts [(hab rfl).elim, hf.disjoint q h', (hf.disjoint q h).symm,
        (extend e q).prop.unique a h b h' hab]⟩

theorem add_val : (hf.add q).val = insert f (extend e q).val := rfl

theorem add_card : (hf.add q).val.card = q.val.card + 1 := by
  rw [add_val, Finset.card_insert_of_notMem (hf.notMem q), ← extend_card]

theorem contains_add : Contains e q (hf.add q) := by
  refine ⟨fun a ha => Finset.mem_insert_of_mem ((contains_extend q).pair a ha), fun j hj => ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha h => ?_⟩
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hf.new _ h j rfl
  · exact (Finset.mem_filter.mp ((contains_extend q).free j hj)).2 a ha h

/-- The letters of the additional pair are not free. -/
theorem add_unused {i : Fin l} (hi : i ∈ ends f) : i ∉ unused (hf.add q) := fun h =>
  (Finset.mem_filter.mp h).2 f (Finset.mem_insert_self _ _) hi

theorem add_injective : Function.Injective (hf.add : Matching (w ∘ e) → Matching w) := by
  intro q q' h
  refine extend_injective e (Subtype.ext ?_)
  rw [← Finset.erase_insert (hf.notMem q), ← Finset.erase_insert (hf.notMem q'), ← add_val hf q, h]
  rfl

/-- Every matching which contains `f`, and otherwise only pairs of letters of the subword, comes
from a matching of the subword. -/
theorem add_surjective (p : Matching w) (h : f ∈ p.val)
    (hp : ∀ a ∈ p.val, a ≠ f → ∀ i ∈ ends a, ∃ j, e j = i) : ∃ q, hf.add q = p := by
  let p' : Matching w := ⟨p.val.erase f, by
    have hs := Finset.erase_subset f p.val
    exact ⟨fun a ha => p.prop.ordered a (hs ha), fun a ha => p.prop.separate a (hs ha),
      fun a ha b hb => p.prop.unique a (hs ha) b (hs hb)⟩⟩
  obtain ⟨q, hq⟩ := extend_surjective e p' fun a ha i hi =>
    hp a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha) i hi
  refine ⟨q, Subtype.ext ?_⟩
  rw [add_val, hq]
  exact Finset.insert_erase h

/-- The pairs of the larger matching can be numbered such that the pairs of `q` come first, in their
order, and then the additional pair `f`. -/
theorem numbering_exists : ∃ σ : Fin (q.val.card + 1) ≃ Fin (hf.add q).val.card,
    (∀ i, σ i.castSucc = (hf.contains_add q).edges i) ∧
      label (hf.add q) (σ (Fin.last _)) = f := by
  obtain ⟨j, hj⟩ := label_surj (hf.add q) f (Finset.mem_insert_self _ _)
  let g : Fin (q.val.card + 1) → Fin (hf.add q).val.card :=
    Fin.lastCases j (hf.contains_add q).edges
  have h1 (i) : g (Fin.castSucc i) = (hf.contains_add q).edges i := Fin.lastCases_castSucc _
  have h2 : g (Fin.last _) = j := Fin.lastCases_last
  have h3 (i) : j ≠ (hf.contains_add q).edges i := fun h => hf.notMem q (by
    rw [← hj, h, Contains.edges_label]
    exact (contains_extend q).pair _ (label_mem q i))
  have hg : Function.Injective g := by
    intro a b
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact fun _ => rfl
      | cast b => rw [h1, h2]; exact fun h => (h3 b h).elim
    | cast a =>
      induction b using Fin.lastCases with
      | last => rw [h1, h2]; exact fun h => (h3 a h.symm).elim
      | cast b =>
        rw [h1, h1]
        exact fun h => congrArg _ ((hf.contains_add q).edges.injective h)
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg, by simp only [Fintype.card_fin, add_card]⟩), h1, (congrArg _ h2).trans hj⟩

end NewPair

end HTProof.Pairing.Subword
end
