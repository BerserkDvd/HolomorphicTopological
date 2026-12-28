module

public import HTProof.Fields.IntrinsicWeightOrdered
public import HTProof.Fields.Wall.SourceEdge

/-!
# Tuples of words for two bulk couplings whose difference contains only unpaired fields

Layer F, for statement D13 of `SPEC.md`. Let `S` be a set of fields of the bulk, no two of which are
paired. Let the coupling of the bulk below the wall be given by words `b`, each of which has at most
one letter which is not from `S`. Let the difference of the couplings above and below the wall be
given by words `w` with only letters from `S`. The words `y` on the wall contain only restrictions
of letters from `S` and fields of the wall (`SeparatedLetters`).

In the theory with the additional letters `e` and `f` the words of the bulk are those of `b` and
`e w`, and the words on the wall are those of `y` and the source of `f`. Every bulk edge joins the
letter `e` or a letter which is not from `S` to a letter from `S` or to `f`. So only graphs with a
single edge have vertices of both kinds (`tupleValue_higher`), and there are two types of them: an
edge between a word of `b` and a word of `y`, and the edge from the letter `e` of a word `e w` to
the source (`tupleValue_difference`, `tupleValue_common`). A word of the bulk with only letters from
`S` is not joined to a word of the coupling on the wall (`tupleValue_unpaired`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul Operator.PairingData JetWord
open MvPolynomial (C)
open scoped Classical

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t : ℕ} {P : Parameters R}

/-- Two coefficients, in their order. -/
theorem collect_two (f u : Fin 2 → ℕ) (c : Fin 2 → R) :
    collect f u c Finset.univ = interchange (u 0) (f 1) • (c 0 * c 1) := by
  rw [collect, indices_univ]
  simp [koszulPairs]

section Letters

omit [Ring R] [Algebra ℂ R] in
/-- The letters of a word with letters `e` in front. -/
theorem toWord_label {ν μ : Type} {H : ℕ} (x : StepWord ν H) (i : ν → μ) (e : μ)
    (a : Fin (x.toWord i e).len) : (a.val < x.len ∧ (x.toWord i e).label a = e) ∨
      ∃ c, a.val = x.len + c.val ∧ (x.toWord i e).label a = i (x.word.label c) := by
  induction a using Fin.addCases (m := x.len) (n := x.word.len) with
  | left a => exact .inl ⟨a.isLt, Fin.append_left (fun _ => e) (i ∘ x.word.label) a⟩
  | right a => exact .inr ⟨a, rfl, Fin.append_right (fun _ => e) (i ∘ x.word.label) a⟩

variable {b w : Family ι (h+0) R} {y : Family (Label ι κ 0) h R}

/-- The words of `b`, and the words of `w` with the letter `e` in front. These are the words of the
coupling `g₀ + e (g₁ - g₀)` of the bulk. -/
abbrev withDifference (b w : Family ι (h+0) R) : StepFamily ι (h+0) R :=
  (StepFamily.plain b).add (StepFamily.letter 1 w)

/-- The words on the wall together with the source. -/
abbrev withSource (t : ℕ) (y : Family (Label ι κ 0) h R) : Family (Label (ι ⊕ Bool) κ 0) h R :=
  (wallLift (.plain y)).add (source ι κ R h t 1)

/-- All words, as words in the letters of the bulk and of the wall. -/
abbrev wordAt (t : ℕ) (b w : Family ι (h+0) R) (y : Family (Label ι κ 0) h R) :
    (withDifference b w).Index ⊕ (withSource t y).Index → JetWord ((ι ⊕ Bool) ⊕ κ) (h+0) :=
  Sum.elim (bulkWord κ ∘ (bulkLift (withDifference b w)).word) (defectWord ∘ (withSource t y).word)

/-- **The letters of the words of two couplings of the bulk and of a coupling on the wall.** No two
letters from the set `S` of fields of the bulk are paired. Every word of `b` has at most one letter
which is not from `S`. The words of `w` consist of letters from `S`, and the words of `y` of
restrictions of letters from `S` and of fields of the wall. -/
structure SeparatedLetters (G : PairingData ι (h+0) (t+1)) (S : Set ι) (b w : Family ι (h+0) R)
    (y : Family (Label ι κ 0) h R) : Prop where
  pair : ∀ i ∈ S, ∀ j ∈ S, G.pair i j = 0
  common : ∀ k a c, (b.word k).label a ∉ S → (b.word k).label c ∉ S → a = c
  difference : ∀ k a, (w.word k).label a ∈ S
  wall : ∀ k a c, (y.word k).label a = .inl c → c.1 ∈ S

/-- The letters of the first type: the letter `e` and the fields which are not from `S`. -/
def FirstType (S : Set ι) : ι ⊕ Bool → Prop := Sum.elim (· ∉ S) (· = false)

variable {G : PairingData ι (h+0) (t+1)} {S : Set ι}

/-- The restricted letters of the words on the wall are from `S`. -/
theorem wall_letters (hS : SeparatedLetters G S b w y) (j : y.Index) (a) {i}
    (hi : ((withSource t y).word (.inl j)).label a = .inl i) : ∃ l ∈ S, i.1 = .inl l := by
  rcases toWord_label _ stepWallLabel (.inl (.inr false, 0)) a with h1 | ⟨c, -, h1⟩
  · exact absurd h1.1 (Nat.not_lt_zero _)
  · have h2 := h1.symm.trans hi
    rcases h3 : (y.word j).label c with q | q <;>
      rw [show ((StepFamily.plain y).word j).word.label c = _ from h3] at h2
    · exact ⟨q.1, hS.wall j c q h3, (congrArg Prod.fst (Sum.inl.inj h2)).symm⟩
    · exact absurd h2 (by simp [stepWallLabel])

/-- The words on the wall contain no letters of the first type. -/
theorem withSource_letters (hS : SeparatedLetters G S b w y) (j : (withSource t y).Index) (a) {i}
    (hi : ((withSource t y).word j).label a = .inl i) : ¬FirstType S i.1 := by
  rcases j with j | j
  · obtain ⟨l, hl, h1⟩ := wall_letters hS j a hi
    rw [h1]
    exact not_not.mpr hl
  · rw [← Sum.inl.inj hi]
    exact fun h1 => Bool.false_ne_true h1.symm

omit [Ring R] [Algebra ℂ R] in
/-- A letter of the given theory in a word of the bulk with the letter `e` is from `S`. -/
theorem difference_letters (hS : SeparatedLetters G S b w y) (k : w.Index) (a) :
    (a.val = 0 ∧ ((bulkLift (withDifference b w)).word (.inr k)).label a = .inr false) ∨
      ∃ i ∈ S, ((bulkLift (withDifference b w)).word (.inr k)).label a = .inl i := by
  rcases toWord_label _ (Sum.inl : ι → ι ⊕ Bool) (.inr false) a with h1 | ⟨c, -, h1⟩
  · exact .inl ⟨Nat.lt_one_iff.mp h1.1, h1.2⟩
  · exact .inr ⟨_, hS.difference k c, h1⟩

omit [Ring R] [Algebra ℂ R] in
/-- A word of the bulk has at most one letter of the first type. -/
theorem withDifference_letters (hS : SeparatedLetters G S b w y) (k : (withDifference b w).Index)
    (a c) (ha : FirstType S (((bulkLift (withDifference b w)).word k).label a))
    (hc : FirstType S (((bulkLift (withDifference b w)).word k).label c)) : a = c := by
  rcases k with k | k
  · rcases toWord_label _ (Sum.inl : ι → ι ⊕ Bool) (.inr false) a with h1 | ⟨a', h1, h2⟩
    · exact absurd h1.1 (Nat.not_lt_zero _)
    rcases toWord_label _ (Sum.inl : ι → ι ⊕ Bool) (.inr false) c with h3 | ⟨c', h3, h4⟩
    · exact absurd h3.1 (Nat.not_lt_zero _)
    rw [show ((bulkLift (withDifference b w)).word (.inl k)).label a = _ from h2] at ha
    rw [show ((bulkLift (withDifference b w)).word (.inl k)).label c = _ from h4] at hc
    have h5 : a' = c' := hS.common k a' c' ha hc
    exact Fin.ext (h1.trans ((congrArg (0 + ·.val) h5).trans h3.symm))
  · rcases difference_letters hS k a with h1 | ⟨i, hi, h1⟩
    · rcases difference_letters hS k c with h2 | ⟨i, hi, h2⟩
      · exact Fin.ext (h1.1.trans h2.1.symm)
      · rw [h2] at hc
        exact absurd hi hc
    · rw [h1] at ha
      exact absurd hi ha

end Letters

section Tuples

variable {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t} {S : Set ι}
  {b w : Family ι (h+0) R} {y : Family (Label ι κ 0) h R} (hS : SeparatedLetters G S b w y)
  (ℏ : R) {n : ℕ}

variable (G A b w y) in
/-- The contribution of a tuple of words to the vector field. -/
def tupleValue (e : Fin (n+1) → (withDifference b w).Index ⊕ (withSource t y).Index) :
    Local G.withStep.odd A 0 ⊗[ℂ] R :=
  Finite.etaTuple (G := G.withStep) (A := A) ℏ (bulkLift (withDifference b w)) (withSource t y)
    (masterOrientation h t 0 1) one_pos e

theorem marked_two {α β : Type} (k : α) (j : β) : marked ![Sum.inl (β := β) k, .inr j] = {1} := by
  ext v
  fin_cases v <;> simp [marked]

include hS

/-- **Only single edges contribute.** -/
theorem tuple_single (e : Fin (n+1) → (withDifference b w).Index ⊕ (withSource t y).Index)
    (hd : (marked e).Nonempty) (hu : (marked e)ᶜ.Nonempty)
    (p : Matching (JetWord.owner (wordAt t b w y ∘ e)))
    (hn : pairTerm G.withStep A (marked e) hd hu one_pos (masterOrientation h t 0 1)
      (JetWord.owner (wordAt t b w y ∘ e)) (JetWord.labels (wordAt t b w y ∘ e))
        (JetWord.jets (wordAt t b w y ∘ e)) p ≠ 0) : n = 1 ∧ p.val.card = 1 := by
  have h1 (j : (withSource t y).Index) (a) {i} (hi : (wordAt t b w y (.inr j)).label a = .inl i) :
      ¬FirstType S i := by
    change (asJet (((withSource t y).word j).label a)).1 = _ at hi
    rcases h2 : ((withSource t y).word j).label a with q | q
    · rw [h2] at hi
      exact Sum.inl.inj hi ▸ withSource_letters hS j a h2
    · rw [h2] at hi
      exact absurd hi (by simp [asJet])
  refine single_edge G.withStep A hd hu one_pos _ (b := FirstType S)
    (fun v u a c i j _ _ hp => ?_) (fun v a i hi hb hv => ?_)
      (fun v a c i j hi hj hb hb' => ?_) p hn
  · rcases i with i | _ | _
    · rcases j with j | _ | _
      · exact not_and_or.mp fun h2 => hp (hS.pair i h2.1 j h2.2)
      · exact .inr rfl
      · exact absurd rfl hp
    · exact .inl rfl
    · rcases j with j | _ | _
      · exact absurd rfl hp
      · exact .inr rfl
      · exact absurd rfl hp
  · have h2 := (Finset.mem_filter.mp hv).2
    rcases h3 : e v with k | k
    · rw [h3] at h2
      exact Bool.false_ne_true h2
    · have h4 (x) (hx : e v = x) : ∃ a, (wordAt t b w y x).label a = .inl i := hx ▸ ⟨a, hi⟩
      obtain ⟨a', ha'⟩ := h4 _ h3
      exact h1 k a' ha' hb
  · have h4 (x) (hx : e v = x) : ∀ a c, (wordAt t b w y x).label a = .inl i →
        (wordAt t b w y x).label c = .inl j → a = c := by
      intro a c hi hj
      rcases x with k | k
      · exact withDifference_letters hS k a c (Sum.inl.inj hi ▸ hb) (Sum.inl.inj hj ▸ hb')
      · exact absurd hb (h1 k a hi)
    exact h4 _ rfl a c hi hj

/-- Tuples of three or more words do not contribute. -/
theorem tupleValue_higher (hn : n ≠ 1)
    (e : Fin (n+1) → (withDifference b w).Index ⊕ (withSource t y).Index) :
    tupleValue G A b w y ℏ e = 0 := by
  unfold tupleValue Finite.etaTuple
  split
  · rename_i hd
    refine Finset.sum_eq_zero fun p _ => (etaTerm_pair ..).trans ?_
    exact (congrArg (· ⊗ₜ[ℂ] _) (not_not.mp fun h1 =>
      hn (tuple_single hS e hd.1 hd.2 p h1).1)).trans (zero_tmul _ _)
  · rfl

/-- The contribution of a word of the bulk and a word on the wall. -/
theorem tupleValue_two (k : (withDifference b w).Index) (j : (withSource t y).Index)
    (hd : ({1} : Finset (Fin 2)).Nonempty) (hu : ({1} : Finset (Fin 2))ᶜ.Nonempty) :
    tupleValue G A b w y ℏ ![.inl k, .inr j] = pairSum G.withStep A hd hu one_pos
        ![bulkWord κ ((bulkLift (withDifference b w)).word k), defectWord ((withSource t y).word j)]
          ⊗ₜ[ℂ] (interchange ((withDifference b w).parity k) (degree (Sum.elim G.withStep.odd A.odd)
            (defectWord ((withSource t y).word j))) •
              ((withDifference b w).coeff k * (withSource t y).coeff j)) := by
  generalize hD : ({1} : Finset (Fin 2)) = D at hd hu
  rw [← marked_two k j] at hD
  subst hD
  have hX : wordAt t b w y ∘ ![.inl k, .inr j] =
      ![bulkWord κ ((bulkLift (withDifference b w)).word k),
        defectWord ((withSource t y).word j)] := by
    funext v
    fin_cases v <;> rfl
  have h1 := tuple_single (A := A) hS ![.inl k, .inr j] hd hu
  unfold tupleValue Finite.etaTuple
  rw [dite_eq_left ⟨hd, hu⟩, ← hX]
  unfold pairSum
  rw [sum_tmul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [etaTerm_pair]
  split
  · rename_i h2
    exact congrArg (_ ⊗ₜ[ℂ] ·) ((congrArg₂ (· * ·) ((congrArg (fun m => ℏ ^ loops 2 m) h2).trans
      (pow_zero ℏ)) (collect_two _ _ _)).trans (one_mul _))
  · rename_i h2
    exact (congrArg (· ⊗ₜ[ℂ] _) (not_not.mp fun h0 => h2 (h1 p h0).2)).trans (zero_tmul _ _)

/-- A word `e w` is not joined to a word of the coupling on the wall. -/
theorem tupleValue_difference (k : w.Index) (j : y.Index) :
    tupleValue (t := t) G A b w y ℏ ![.inl (.inr k), .inr (.inl j)] = 0 := by
  have h0 : ({1} : Finset (Fin 2)).Nonempty ∧ ({1} : Finset (Fin 2))ᶜ.Nonempty ∧
      (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [tupleValue_two hS ℏ (.inr k) (.inl j) h0.1 h0.2.1, pairSum_zero one_pos h0.1 h0.2.1 h0.2.2,
    zero_tmul]
  intro a c i hi
  obtain ⟨l, hl, h1⟩ := wall_letters hS j c hi
  rw [h1]
  rcases difference_letters hS k a with h2 | ⟨i, hi, h2⟩
  · rw [h2.2]
    rfl
  · rw [h2]
    exact hS.pair i hi l hl

/-- A word of the bulk with only letters from `S` is not joined to a word of the coupling on the
wall. -/
theorem tupleValue_unpaired (k : b.Index) (hk : ∀ a, (b.word k).label a ∈ S) (j : y.Index) :
    tupleValue (t := t) G A b w y ℏ ![.inl (.inl k), .inr (.inl j)] = 0 := by
  have h0 : ({1} : Finset (Fin 2)).Nonempty ∧ ({1} : Finset (Fin 2))ᶜ.Nonempty ∧
      (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [tupleValue_two hS ℏ (.inl k) (.inl j) h0.1 h0.2.1, pairSum_zero one_pos h0.1 h0.2.1 h0.2.2,
    zero_tmul]
  intro a c i hi
  obtain ⟨l, hl, h1⟩ := wall_letters hS j c hi
  rcases toWord_label _ (Sum.inl : ι → ι ⊕ Bool) (.inr false) a with h2 | ⟨a', -, h2⟩
  · exact absurd h2.1 (Nat.not_lt_zero _)
  · rw [show ((bulkLift (withDifference b w)).word (.inl k)).label a = _ from h2, h1]
    exact hS.pair _ (hk a') l hl

/-- A word without the letter `e` is not joined to the source. -/
theorem tupleValue_common (k : b.Index) (j : (source ι κ R h t 1).Index) :
    tupleValue (t := t) G A b w y ℏ ![.inl (.inl k), .inr (.inr j)] = 0 := by
  have h0 : ({1} : Finset (Fin 2)).Nonempty ∧ ({1} : Finset (Fin 2))ᶜ.Nonempty ∧
      (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [tupleValue_two hS ℏ (.inl k) (.inr j) h0.1 h0.2.1, pairSum_zero one_pos h0.1 h0.2.1 h0.2.2,
    zero_tmul]
  intro a c i hi
  rcases toWord_label _ (Sum.inl : ι → ι ⊕ Bool) (.inr false) a with h1 | ⟨a', -, h1⟩
  · exact absurd h1.1 (Nat.not_lt_zero _)
  · rw [show ((bulkLift (withDifference b w)).word (.inl k)).label a = _ from h1, ← Sum.inl.inj hi]
    rfl

end Tuples

end HTProof.Pairing.Defect.Intrinsic.Wall
end
