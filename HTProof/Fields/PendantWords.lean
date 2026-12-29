module

public import HTProof.Fields.SortedTerms
public import HTProof.Fields.Wall.SourceEdge
public import HTProof.Universal.PendantVertices

/-!
# Words of the bulk which can be joined only once

Layer F, for statements D12, D13 and D21 of `SPEC.md`. Let `b` be a type of fields of the bulk, for
example some of the momenta. We consider words `v` of the bulk with at most one letter of type `b`,
such that every pairing of one of their letters with another letter contains a letter of type `b`.
An example is the word `b_m Q` with a momentum `b_m` of type `b` and an operator `Q` in the fields
whose momenta are of type `b`. Let the other words of the bulk and the words on the defect have no
letters of type `b` (`Attached`).

* `pendant_edge`, `tuple_edge`: in a graph the vertices with the words `v` have in total at most as
  many edges as there are such vertices. So a connected tight graph with a vertex on the defect and
  such a vertex consists of one edge between these two vertices (`laman_pendant`).
* `Attached.edge`: the same for a tuple of words from given families.
* `Finite.orderedEta_attached`: the sum over graphs for all words of the bulk is the sum for the
  other words plus the sum for the words `v` alone.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Koszul Operator.PairingData JetWord
open Graph.Defect.Intrinsic (laman_pendant)
open scoped Classical

variable {ι κ : Type} {h t r s : ℕ}

section Edge

variable {n : ℕ} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {D : Finset (Fin (n+1))}
  {X : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)} {b : ι → Prop}

/-- **Vertices with few edges.** Let the letters of type `b` be only at the vertices in `B`, at most
one at each of them, and let every pairing of a letter at such a vertex contain a letter of type
`b`. Then a connected tight graph with a nonzero Wick factor has two vertices and one edge. -/
theorem pendant_edge (hD : D.Nonempty) (h0 : 0 < h+r+(t+s)) {B : Finset (Fin (n+1))}
    (hB : B.Nonempty) (hBD : Disjoint B D)
    (h1 : ∀ v u a c i j, v ∈ B ∨ u ∈ B → (X v).label a = .inl i → (X u).label c = .inl j →
      G.pair i j ≠ 0 → b i ∨ b j)
    (h2 : ∀ v a i, (X v).label a = .inl i → b i → v ∈ B)
    (h3 : ∀ v a c i j, (X v).label a = .inl i → (X v).label c = .inl j → b i → b j → a = c)
    (p : Matching (JetWord.owner X)) (hg : (graph p).Connected)
    (hl : Graph.Defect.Intrinsic.Laman D (graph p)
      (colors D (JetWord.owner X) (JetWord.labels X) p) h t r s)
    (hp : ∀ e ∈ p.val, pair G A D (JetWord.owner X) (JetWord.labels X) e ≠ 0) :
    n = 1 ∧ p.val.card = 1 := by
  let w := JetWord.owner X
  let y := JetWord.labels X
  have hx (i : Fin (JetWord.size X)) : ∃ a, (X (w i)).label a = y i := by
    obtain ⟨a, ha⟩ := JetWord.place_surj X (rfl : JetWord.owner X i = JetWord.owner X i)
    exact ⟨a, by rw [← JetWord.labels_place X, ha]⟩
  -- the pairs with a letter at a vertex in `B`
  let q : Matching w := ⟨p.val.filter fun f => w (ofLex f).1 ∈ B ∨ w (ofLex f).2 ∈ B,
    fun f hf => p.prop.ordered f (Finset.mem_filter.mp hf).1,
    fun f hf => p.prop.separate f (Finset.mem_filter.mp hf).1,
    fun f hf f' hf' => p.prop.unique f (Finset.mem_filter.mp hf).1 f' (Finset.mem_filter.mp hf').1⟩
  have hq : (Finset.univ.filter fun e => (graph p).src e ∈ B ∨ (graph p).tgt e ∈ B).card ≤
      q.val.card :=
    Finset.card_le_card_of_injOn (label p) (fun e he => Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨label_mem p e, (Finset.mem_filter.mp he).2⟩)) (label p).injective.injOn
  have hle : q.val.card ≤ B.card := by
    refine card_pairs_le q (fun i => ∃ c, y i = .inl c ∧ b c) B (fun f hf => ?_) ?_
    · obtain ⟨hf1, hf2⟩ := Finset.mem_filter.mp hf
      have k1 := hp f hf1
      obtain ⟨i, hi, c, hic, hbc⟩ : ∃ i ∈ ends f, ∃ c, y i = .inl c ∧ b c := by
        unfold pair at k1
        split at k1
        · exact absurd rfl k1
        · obtain ⟨a, ha⟩ := hx (ofLex f).1
          obtain ⟨a', ha'⟩ := hx (ofLex f).2
          rcases k3 : y (ofLex f).1 with i | i <;> rcases k4 : y (ofLex f).2 with j | j <;>
            simp only [y] at k3 k4 <;> simp only [k3, k4] at k1
          · rcases h1 _ _ a a' i j hf2 (ha.trans k3) (ha'.trans k4) k1 with k5 | k5
            · exact ⟨_, by simp [ends], i, k3, k5⟩
            · exact ⟨_, by simp [ends], j, k4, k5⟩
          · exact absurd rfl k1
          · exact absurd rfl k1
          · refine absurd (ite_eq_right fun h4 => ?_) k1
            exact hf2.elim (fun h5 => Finset.disjoint_left.mp hBD h5 h4.1)
              fun h5 => Finset.disjoint_left.mp hBD h5 h4.2
      obtain ⟨a, ha⟩ := hx i
      exact ⟨i, hi, ⟨c, hic, hbc⟩, h2 _ a c (ha.trans hic) hbc⟩
    · rintro i j hij ⟨c, hic, hbc⟩ ⟨c', hjc, hbc'⟩
      obtain ⟨v, a, a', rfl, rfl⟩ := JetWord.same_owner X hij
      rw [h3 v a a' c c' ((JetWord.labels_place X v a).symm.trans hic)
        ((JetWord.labels_place X v a').symm.trans hjc) hbc hbc']
  obtain ⟨k1, k2⟩ := laman_pendant hg hD h0 hl hB hBD (hq.trans hle)
  exact ⟨by omega, k2⟩

/-- The same for a tuple `e` of words `Z x`, where `T x` says which words are the ones with few
edges. -/
theorem tuple_edge {I : Type} {Z : I → JetWord (ι ⊕ κ) (h+r)} {T : I → Prop}
    (k1 : ∀ x, T x → ∀ a l, (Z x).label a = .inl l → ∀ j, G.pair l j ≠ 0 ∨ G.pair j l ≠ 0 →
      b l ∨ b j)
    (k2 : ∀ x a l, (Z x).label a = .inl l → b l → T x)
    (k3 : ∀ x a a' l l', (Z x).label a = .inl l → (Z x).label a' = .inl l' → b l → b l' → a = a')
    (e : Fin (n+1) → I) (hD : D.Nonempty) (h0 : 0 < h+r+(t+s)) (hT : ∀ z, T (e z) → z ∉ D)
    {a₀ : Fin (n+1)} (ha : T (e a₀)) (q : Matching (JetWord.owner (Z ∘ e)))
    (hg : (graph q).Connected) (hl : Graph.Defect.Intrinsic.Laman D (graph q)
      (colors D (JetWord.owner (Z ∘ e)) (JetWord.labels (Z ∘ e)) q) h t r s)
    (hp : ∀ f ∈ q.val, pair G A D (JetWord.owner (Z ∘ e)) (JetWord.labels (Z ∘ e)) f ≠ 0) :
    n = 1 ∧ q.val.card = 1 := by
  let B : Finset (Fin (n+1)) := Finset.univ.filter fun z => T (e z)
  have hB (z) : z ∈ B ↔ T (e z) := by simp [B]
  exact pendant_edge (G := G) (A := A) hD h0 ⟨a₀, (hB _).mpr ha⟩
    (Finset.disjoint_left.mpr fun z hz => hT z ((hB z).mp hz))
    (fun z z' a a' l l' hz hl hl' hp => hz.elim
      (fun hz => k1 _ ((hB z).mp hz) a l hl l' (.inl hp))
      fun hz => (k1 _ ((hB z').mp hz) a' l' hl' l (.inr hp)).symm)
    (fun z a l hl hb => (hB z).mpr (k2 _ a l hl hb))
    (fun z a a' l l' => k3 (e z) a a' l l') q hg hl hp

end Edge

section Families

variable {R : Type}

/-- **Words of the bulk which can be joined only once.** The words of `c` and of `y` contain no
letters of type `b`. A word of `v` contains at most one, and every pairing of a letter of such a
word with another letter contains a letter of type `b`. -/
structure Attached (G : PairingData ι (h+r) (t+s)) (b : ι → Prop) (c v : Family ι (h+r) R)
    (y : Family (Label ι κ r) h R) : Prop where
  common : ∀ k a, ¬b ((c.word k).label a)
  wall : ∀ k a i, (y.word k).label a = .inl i → ¬b i.1
  unique : ∀ k a a', b ((v.word k).label a) → b ((v.word k).label a') → a = a'
  paired : ∀ k a j, G.pair ((v.word k).label a) j ≠ 0 ∨ G.pair j ((v.word k).label a) ≠ 0 →
    b ((v.word k).label a) ∨ b j

variable [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {ℏ : R}
  {b : ι → Prop} {c v : Family ι (h+r) R} {y : Family (Label ι κ r) h R}

omit [Ring R] [Algebra ℂ R] in
/-- A letter of type `b` does not occur on the defect. -/
theorem Attached.wall_word (hv : Attached G b c v y) (k : y.Index) (a) {l : ι}
    (hl : (defectWord (y.word k)).label a = .inl l) : ¬b l := fun hb => by
  change (asJet ((y.word k).label a)).1 = .inl l at hl
  rcases h3 : (y.word k).label a with m | m <;> rw [h3] at hl
  · exact hv.wall k a m h3 (Sum.inl.inj hl ▸ hb)
  · exact absurd hl (by simp [asJet])

omit [Ring R] [Algebra ℂ R] in
/-- **Only single edges.** A connected tight graph for a tuple of words with a word of `v` has two
vertices and one edge. -/
theorem Attached.edge (hv : Attached G b c v y) (h0 : 0 < h+r+(t+s)) {n : ℕ}
    (e : Fin (n+1) → (c.add v).Index ⊕ y.Index) (hD : (marked e).Nonempty) {a₀ : Fin (n+1)}
    (ha : ∃ k, e a₀ = .inl (.inr k))
    (q : Matching (JetWord.owner (Finite.jointWord (c.add v) y ∘ e))) (hg : (graph q).Connected)
    (hl : Graph.Defect.Intrinsic.Laman (marked e) (graph q)
      (colors (marked e) (JetWord.owner (Finite.jointWord (c.add v) y ∘ e))
        (JetWord.labels (Finite.jointWord (c.add v) y ∘ e)) q) h t r s)
    (hp : ∀ f ∈ q.val, pair G A (marked e) (JetWord.owner (Finite.jointWord (c.add v) y ∘ e))
      (JetWord.labels (Finite.jointWord (c.add v) y ∘ e)) f ≠ 0) : n = 1 ∧ q.val.card = 1 := by
  refine tuple_edge (b := b) (T := fun x => ∃ k, x = .inl (.inr k)) ?_ ?_ ?_ e hD h0
    (fun z hz hm => ?_) ha q hg hl hp
  · rintro _ ⟨k, rfl⟩ a l hl j hj
    obtain rfl := Sum.inl.inj hl
    exact hv.paired k a j hj
  · rintro ((k | k) | k) a l hl hb
    · exact absurd (Sum.inl.inj hl ▸ hb) (hv.common k a)
    · exact ⟨k, rfl⟩
    · exact absurd hb (hv.wall_word k a hl)
  · rintro ((k | k) | k) a a' l l' hl hl' hb hb'
    · exact absurd (Sum.inl.inj hl ▸ hb) (hv.common k a)
    · exact hv.unique k a a' (Sum.inl.inj hl ▸ hb) (Sum.inl.inj hl' ▸ hb')
    · exact absurd hb (hv.wall_word k a hl)
  · obtain ⟨k, hk⟩ := hz
    have h3 := (Finset.mem_filter.mp hm).2
    rw [hk] at h3
    exact Bool.false_ne_true h3

namespace Finite

/-- The terms with only words of the second family of the bulk. -/
theorem sortedTerm_inr_bulk {i j : ℕ} (u : Fin i → v.Index) (w : Fin (j+1) → y.Index) :
    sortedTerm G A ℏ (c.add v) y (Sum.inr ∘ u) w = sortedTerm G A ℏ v y u w := by
  rw [sortedTerm_tuple, sortedTerm_tuple]
  rfl

/-- A nonzero term with a word of `v` has one word of the bulk and one word on the defect. -/
theorem sortedTerm_attached (hv : Attached G b c v y) (h0 : 0 < h+r+(t+s)) {i j : ℕ}
    {u : Fin (i+1) → (c.add v).Index} (w : Fin (j+1) → y.Index) {a₀ : Fin (i+1)}
    (ha : (u a₀).isRight = true) (hn : sortedTerm G A ℏ (c.add v) y u w ≠ 0) : i = 0 ∧ j = 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hg, -, hl, hp⟩ := orderedTerm_support hq
  obtain ⟨k, hk⟩ := Sum.isRight_iff.mp ha
  have h1 := (hv.edge (G := G) (A := A) h0 (sortedTuple u w)
    ⟨Fin.natAdd (i+1) (0 : Fin (j+1)), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, congrArg Sum.isRight (Fin.append_right (n := j+1) _ _ 0)⟩⟩
    (a₀ := Fin.castAdd (j+1) a₀)
    ⟨k, (Fin.append_left (n := j+1) _ _ a₀).trans (congrArg Sum.inl hk)⟩ q hg hl hp).1
  omega

/-- **The sum over graphs is additive** if words which can be joined only once are added to the
words of the bulk. -/
theorem orderedEta_attached (hv : Attached G b c v y) (h0 : 0 < h+r+(t+s)) (N : ℕ) :
    orderedEta G A ℏ (c.add v) y N = orderedEta G A ℏ c y N + orderedEta G A ℏ v y N := by
  rw [orderedEta_sorted, orderedEta_sorted, orderedEta_sorted, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add]
  refine congrArg _ ?_
  let f : (Fin (i+1) → c.Index) ⊕ (Fin (i+1) → v.Index) → Fin (i+1) → (c.add v).Index :=
    Sum.elim (Sum.inl ∘ ·) (Sum.inr ∘ ·)
  have hf : Function.Injective f := by
    rintro (u | u) (u' | u') hu
    · exact congrArg Sum.inl (Sum.inl_injective.comp_left hu)
    · exact absurd (congrFun hu 0) Sum.inl_ne_inr
    · exact absurd (congrFun hu 0) Sum.inr_ne_inl
    · exact congrArg Sum.inr (Sum.inr_injective.comp_left hu)
  refine (Fintype.sum_of_injective f hf (fun z => ∑ w, sortedTerm G A ℏ (c.add v) y (f z) w) _
    (fun u hu => ?_) fun _ => rfl).symm.trans ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ =>
        sortedTerm_inl_bulk v u w)
      (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => sortedTerm_inr_bulk u w)))
  refine Finset.sum_eq_zero fun w _ => by_contra fun hn => ?_
  -- a tuple with words of both families has at least two words of the bulk
  by_cases hr : ∃ a, (u a).isRight = true
  · obtain ⟨a, ha⟩ := hr
    obtain ⟨k, hk⟩ := Sum.isRight_iff.mp ha
    obtain ⟨rfl, -⟩ := sortedTerm_attached hv h0 w ha hn
    have h1 (a' : Fin (0+1)) : a' = a := (Subsingleton.elim (α := Fin 1) a' a)
    exact hu ⟨.inr fun _ => k, funext fun a' => by rw [h1 a', hk]; rfl⟩
  · push Not at hr
    have hr (a) : (u a).isLeft = true := Sum.not_isRight.mp (hr a)
    exact hu ⟨.inl fun a => (u a).getLeft (hr a), funext fun a => Sum.inl_getLeft _ (hr a)⟩

end Finite

end Families

end HTProof.Pairing.Defect.Intrinsic
end
