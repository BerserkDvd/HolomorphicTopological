module

public import HTProof.Fields.IntrinsicLift
public import HTProof.Fields.Wall.LetterForms
public import HTProof.Fields.Wall.StepField

/-!
# The letters of a tuple of words as a list

Layer F, for statement D13 of `SPEC.md`. The letters of a tuple of words, with their vertices, are
listed word by word (`placed`, `ofFn_wordLetters`). In the theory with the pair of fields `e` and
`f` a word has first the letters `P(∂) e` and then the letters of the given theory. Its letters are
labelled here by `Option ν`, where `none` is the label of `e` (`StepWord.letters`). For a tuple of
words of the bulk and of the wall this gives one list (`stepLetters`), from which one gets the words
in the theory with more fields (`letters_lift`) and the words of the given theory
(`letters_core`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing
open Operator TensorProduct Koszul MvPolynomial
open scoped Classical

variable {ν μ α β : Type} {H l n : ℕ}

/-! ### Lists of placed letters -/

/-- The same letter with another label. -/
def Placed.map (f : α → β) (x : Placed n α H) : Placed n β H := ⟨x.vertex, f x.label, x.jet⟩

/-- The letters `K v` at the vertices `v`, listed vertex by vertex. -/
def placed (K : Fin n → List (α × MvPolynomial (Fin H) ℂ)) : List (Placed n α H) :=
  (List.ofFn fun v => (K v).map fun p => (⟨v, p.1, p.2⟩ : Placed n α H)).flatten

theorem placed_map (f : α → β) (K : Fin n → List (α × MvPolynomial (Fin H) ℂ)) :
    placed (fun v => (K v).map (Prod.map f id)) = (placed K).map (Placed.map f) := by
  simp only [placed, List.map_flatten, List.map_ofFn, Function.comp_def, List.map_map]
  rfl

/-- The letters of the given theory in a list of letters, where `none` is the label of `e`. -/
def oldLetters (K : List (Placed n (Option α) H)) : List (Placed n α H) :=
  K.filterMap fun x => x.label.map fun a => ⟨x.vertex, a, x.jet⟩

theorem oldLetters_placed (K : Fin n → List (Option α × MvPolynomial (Fin H) ℂ)) :
    oldLetters (placed K) = placed fun v => (K v).filterMap fun p => p.1.map fun a => (a, p.2) := by
  simp only [oldLetters, placed, List.filterMap_flatten, List.map_ofFn, Function.comp_def,
    List.filterMap_map, List.map_filterMap, Option.map_map]

/-- The places of the old letters in a list of letters. -/
theorem oldLetters_places (y : Fin l → Placed n (Option ν) H) :
    ∃ (k : ℕ) (f : Fin k ↪o Fin l) (a : Fin k → ν), (∀ r, (y (f r)).label = some (a r)) ∧
      (∀ r, (∀ s, f s ≠ r) → (y r).label = none) ∧
        oldLetters (List.ofFn y) = List.ofFn fun r => ⟨(y (f r)).vertex, a r, (y (f r)).jet⟩ := by
  let S : Finset (Fin l) := Finset.univ.filter fun r => (y r).label ≠ none
  let f := S.orderEmbOfFin rfl
  have h1 (r : Fin l) : r ∈ List.ofFn f ↔ (y r).label ≠ none := by
    rw [List.mem_ofFn, ← Set.mem_range, Finset.range_orderEmbOfFin]
    simp [S]
  choose a ha using fun r =>
    Option.ne_none_iff_exists'.mp ((h1 (f r)).mp (List.mem_ofFn.mpr ⟨r, rfl⟩))
  refine ⟨_, f, a, ha, fun r hr => ?_, ?_⟩
  · by_contra h2
    obtain ⟨s, hs⟩ := List.mem_ofFn.mp ((h1 r).mpr h2)
    exact hr s hs
  · have h2 : List.ofFn f = (List.finRange l).filter fun r => (y r).label.isSome :=
      List.Pairwise.eq_of_mem_iff (r := (· < ·))
        (List.pairwise_ofFn.mpr fun _ _ hij => f.strictMono hij)
        ((List.pairwise_lt_finRange l).filter _) fun r => by
          rw [h1, List.mem_filter, ← Option.isSome_iff_ne_none]
          simp
    have h3 : (List.ofFn f).map y = (List.ofFn y).filter fun x => x.label.isSome := by
      rw [h2, List.ofFn_eq_map, List.filter_map]
      rfl
    have h4 : oldLetters (List.ofFn y) = oldLetters ((List.ofFn f).map y) := by
      rw [h3, oldLetters, oldLetters, List.filterMap_filter]
      refine congrArg (List.filterMap · _) (funext fun x => ?_)
      rcases x.label <;> simp
    rw [h4, oldLetters, List.map_ofFn, List.ofFn_eq_map, List.filterMap_map, List.ofFn_eq_map,
      ← List.filterMap_eq_map]
    refine congrArg (List.filterMap · _) (funext fun r => ?_)
    simp only [Function.comp_apply, ha]
    rfl

/-! ### Words -/

/-- The letters of a word: labels and derivatives. -/
def Operator.JetWord.letters (x : JetWord ν H) : List (ν × MvPolynomial (Fin H) ℂ) :=
  List.ofFn fun k => (x.label k, x.jet k)

/-- The letters of a tuple of words, with their vertices. -/
def wordLetters (x : Fin n → JetWord ν H) (i : Fin (JetWord.size x)) : Placed n ν H :=
  ⟨JetWord.owner x i, JetWord.labels x i, JetWord.jets x i⟩

/-- **The concatenation of the words** lists their letters word by word. -/
theorem ofFn_wordLetters (x : Fin n → JetWord ν H) :
    List.ofFn (wordLetters x) = placed fun v => (x v).letters := by
  let g (p : JetWord.Places x) : Placed n ν H :=
    ⟨(ofLex p).1, (x (ofLex p).1).label (ofLex p).2, (x (ofLex p).1).jet (ofLex p).2⟩
  have h1 : List.ofFn (JetWord.index x) = (List.ofFn fun i => List.ofFn fun k : Fin (x i).len =>
      (toLex ⟨i, k⟩ : JetWord.Places x)).flatten := by
    refine List.Pairwise.eq_of_mem_iff (r := (· < ·))
      (List.pairwise_ofFn.mpr fun _ _ hij => (JetWord.index x).strictMono hij) ?_ fun p => ?_
    · refine List.pairwise_flatten.mpr ⟨fun K hK => ?_, List.pairwise_ofFn.mpr
        fun i i' hi p hp p' hp' => ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hK
        exact List.pairwise_ofFn.mpr fun k k' hk => Sigma.Lex.right _ _ hk
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
        obtain ⟨k', rfl⟩ := List.mem_ofFn.mp hp'
        exact Sigma.Lex.left _ _ hi
    · refine iff_of_true (List.mem_ofFn.mpr ((JetWord.index x).surjective p)) ?_
      exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨(ofLex p).1, rfl⟩,
        List.mem_ofFn.mpr ⟨(ofLex p).2, rfl⟩⟩
  have h2 : List.ofFn (wordLetters x) = (List.ofFn (JetWord.index x)).map g := by
    rw [List.map_ofFn]
    rfl
  simp only [h2, h1, placed, JetWord.letters, List.map_flatten, List.map_ofFn, Function.comp_def]
  rfl

/-- The letters of a word with letters `e` in front, where `none` is the label of `e`. -/
def StepWord.letters (x : StepWord ν H) : List (Option ν × MvPolynomial (Fin H) ℂ) :=
  (List.ofFn x.jet).map (Prod.mk none) ++ x.word.letters.map (Prod.map some id)

/-- The word in a theory with the letters `i a` and `e`. -/
theorem StepWord.letters_toWord (x : StepWord ν H) (i : ν → μ) (e : μ) :
    (x.toWord i e).letters = x.letters.map (Prod.map (fun a => a.elim e i) id) := by
  rw [JetWord.letters, StepWord.letters, JetWord.letters, List.map_append, List.map_map,
    List.map_map, List.map_ofFn, List.map_ofFn, ← List.ofFn_fin_append]
  refine congrArg List.ofFn (funext fun k => ?_)
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [StepWord.toWord]

/-- The letters of the given theory in the word. -/
theorem StepWord.letters_word (x : StepWord ν H) :
    (x.letters.filterMap fun p => p.1.map fun a => (a, p.2)) = x.word.letters := by
  simp only [StepWord.letters, List.filterMap_append, List.filterMap_map, Function.comp_def,
    Option.map_none, List.filterMap_none, List.nil_append]
  exact List.filterMap_some

/-- The number of the odd letters of a word. -/
theorem Operator.JetWord.degree_letters (odd : ν → Bool) (x : JetWord ν H) :
    x.degree odd = x.letters.countP fun p => odd p.1 := by
  have h1 {α : Type} {m : ℕ} (f : Fin m → α) (p : α → Bool) :
      (List.ofFn f).countP p = ∑ i, if p (f i) = true then 1 else 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [List.ofFn_succ, List.countP_cons, ih, Fin.sum_univ_succ, add_comm]
  rw [letters, h1, degree, oddPlaces, Finset.card_filter]

/-- The letter `e` is even, so the odd letters are the odd letters of the given theory. -/
theorem countP_oldLetters {odd : ν → Bool} {odd' : μ → Bool} {i : ν → μ} {e : μ}
    (h1 : ∀ a, odd' (i a) = odd a) (h2 : odd' e = false)
    (K : List (Option ν × MvPolynomial (Fin H) ℂ)) :
    (K.map (Prod.map (fun a => a.elim e i) id)).countP (fun p => odd' p.1) =
      (K.filterMap fun p => p.1.map fun a => (a, p.2)).countP fun p => odd p.1 := by
  rw [List.countP_map, List.countP_filterMap]
  refine List.countP_congr fun ⟨a, P⟩ _ => ?_
  cases a <;> simp [h1, h2]

namespace Defect.Intrinsic.Wall

/-! ### Words of the bulk and of the wall -/

variable {ι κ R : Type} {h : ℕ}

/-- The labels of the given theory in the theory with more fields. -/
def oldLabel : ι ⊕ κ → (ι ⊕ Bool) ⊕ κ := Sum.map .inl id

variable (ι κ) in
/-- The label of the letter `e`. -/
def newLabel : (ι ⊕ Bool) ⊕ κ := .inl (.inr false)

variable (ι κ) in
/-- The label of the letter `f`. -/
def sourceLabel : (ι ⊕ Bool) ⊕ κ := .inl (.inr true)

/-- The label in the theory with more fields, where `none` is the label of `e`. -/
def bigLabel (a : Option (ι ⊕ κ)) : (ι ⊕ Bool) ⊕ κ := a.elim (newLabel ι κ) oldLabel

/-- The lifting of a word on the wall does not change the derivatives, because there are no
holomorphic directions normal to the wall. -/
theorem letters_defectWord (x : JetWord (Label ι κ 0) h) : (defectWord (r := 0) x).letters =
    x.letters.map (Prod.map (fun a => (asJet a).1) id) := by
  rw [JetWord.letters, JetWord.letters, List.map_ofFn]
  refine congrArg List.ofFn (funext fun k => Prod.ext rfl ?_)
  change rename (Fin.castAdd 0) (x.jet k) * ∏ a : Fin 0, _ = x.jet k
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact rename_id_apply (x.jet k)

variable (b : StepFamily ι (h+0) R) (y : StepFamily (Label ι κ 0) h R)

/-- **The letters of the words of the bulk and of the wall**, where `none` is the label of `e`. -/
def stepLetters : b.Index ⊕ y.Index → List (Option (ι ⊕ κ) × MvPolynomial (Fin (h+0)) ℂ) :=
  Sum.elim (fun k => (b.word k).letters.map (Prod.map (Option.map .inl) id))
    fun k => (y.word k).letters.map (Prod.map (Option.map fun a => (asJet a).1) id)

/-- The words in the theory with more fields. -/
theorem letters_lift (i : b.Index ⊕ y.Index) :
    (Sum.elim (bulkWord κ ∘ (bulkLift b).word) (defectWord ∘ (wallLift y).word) i).letters =
      (stepLetters b y i).map (Prod.map bigLabel id) := by
  rcases i with k | k
  · refine Eq.trans (b := ((b.word k).toWord .inl (.inr false)).letters.map (Prod.map .inl id))
      ?_ ?_
    · rw [JetWord.letters, JetWord.letters, List.map_ofFn]
      rfl
    · rw [StepWord.letters_toWord, stepLetters, Sum.elim_inl, List.map_map, List.map_map]
      exact List.map_congr_left fun ⟨a, _⟩ _ => by rcases a with _ | a <;> rfl
  · refine (letters_defectWord ((y.word k).toWord stepWallLabel (.inl (.inr false, 0)))).trans ?_
    rw [StepWord.letters_toWord, stepLetters, Sum.elim_inr, List.map_map, List.map_map]
    exact List.map_congr_left fun ⟨a, _⟩ _ => by rcases a with _ | a | a <;> rfl

/-- The words of the given theory. -/
theorem letters_core (i : b.Index ⊕ y.Index) :
    (Sum.elim (bulkWord κ ∘ b.core.word) (defectWord ∘ y.core.word) i).letters =
      (stepLetters b y i).filterMap fun p => p.1.map fun a => (a, p.2) := by
  have h1 {ν : Type} {H : ℕ} (x : StepWord ν H) (f : ν → ι ⊕ κ) :
      x.word.letters.map (Prod.map f id) = (x.letters.map (Prod.map (Option.map f) id)).filterMap
        fun p => p.1.map fun a => (a, p.2) := by
    rw [← x.letters_word, List.map_filterMap, List.filterMap_map]
    refine congrArg (List.filterMap · x.letters) (funext fun p => ?_)
    rcases h : p.1 <;> simp [h]
  rcases i with k | k
  · refine Eq.trans ?_ (h1 (b.word k) .inl)
    rw [JetWord.letters, JetWord.letters, List.map_ofFn]
    rfl
  · exact (letters_defectWord (y.word k).word).trans (h1 (y.word k) _)

end Defect.Intrinsic.Wall

end HTProof.Pairing
end
