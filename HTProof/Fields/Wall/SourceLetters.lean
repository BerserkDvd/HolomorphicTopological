module

public import HTProof.Fields.Wall.AllSources
public import HTProof.Fields.Wall.LetterSums
public import HTProof.Fields.Wall.SortedSources

/-!
# The letters of a tuple of words with sources in front

Layer D, for statement D13 of `SPEC.md`. Take a tuple `e` of words of the bulk and of the wall. Its
letters are the list `tupleList b y e`, where the letters `e` have the label `none`. In the theory
with the pair of fields `e` and `f` put `c` sources in front of the tuple (`frontTuple c e`). Then

* the letters are the letters of the tuple with `c` sources in front (`letters_front`),
* the vertices of the sources are on the wall (`marked_front`),
* the coefficient is the one of the tuple `e` times a factor for each source (`collect_front`).

The letters `e` of the tuple give the function `lettersAt` of the positions (`letterProduct_tuple`),
and their number is `letterCount` (`length_tuple`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul MvPolynomial Graph
open scoped Classical

namespace Defect.Intrinsic.Wall

variable {ι κ σ J R : Type} [LinearOrder σ] {h t n : ℕ} (b : StepFamily ι (h+0) R)
  (y : StepFamily (Label ι κ 0) h R)

/-- **The letters of a tuple of words** of the bulk and of the wall, with their vertices. The label
`none` stands for the letter `e`. -/
def tupleList (e : Fin n → b.Index ⊕ y.Index) : List (Placed n (Option (ι ⊕ κ)) (h+0)) :=
  placed fun v => stepLetters b y (e v)

/-! ### The letters `e` of the tuple -/

theorem newLetters_tuple (e : Fin n → b.Index ⊕ y.Index) : newLetters (tupleList b y e) =
    (List.ofFn fun v =>
      (Sum.elim (bulkLetters b) (wallLetters y) (e v)).map (Prod.mk v)).flatten := by
  have h1 {ν : Type} {H : ℕ} (x : StepWord ν H) (f : ν → ι ⊕ κ) (v : Fin n) :
      ((x.letters.map (Prod.map (Option.map f) id)).map fun p => (⟨v, p.1, p.2⟩ :
        Placed n (Option (ι ⊕ κ)) H)).filterMap (fun x => x.label.elim (some (x.vertex, x.jet))
          fun _ => none) = (List.ofFn x.jet).map (Prod.mk v) := by
    rw [StepWord.letters, List.map_append, List.map_append, List.filterMap_append]
    simp only [List.map_map, List.filterMap_map, Function.comp_def, Prod.map, Option.map_none,
      Option.map_some, id_eq, Option.elim_none, Option.elim_some, List.filterMap_none,
      List.append_nil]
    exact congrFun List.filterMap_eq_map _
  rw [newLetters, tupleList, placed, List.filterMap_flatten, List.map_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun v => ?_))
  rw [Function.comp_apply]
  rcases e v with k | k
  · exact h1 (b.word k) _ v
  · exact h1 (y.word k) _ v

/-- **The function of the letters `e`.** -/
theorem letterProduct_tuple (e : Fin n → b.Index ⊕ y.Index) (L : ℝ) (j : ℂ)
    (E : Space (h+0) (t+1) → ℂ) : letterProduct L j E (newLetters (tupleList b y e)) =
      lettersAt L j E (tupleLetters (Sum.elim (bulkLetters b) (wallLetters y)) e) := by
  rw [lettersAt_eq, newLetters_tuple]
  refine congrArg (fun K => letterProduct L j E (List.ofFn K).flatten) (funext fun v => ?_)
  unfold tupleLetters
  rw [dite_eq_left v.isLt]

/-- **The number of the letters `e`.** -/
theorem length_tuple (e : Fin (n+1) → b.Index ⊕ y.Index) :
    (newLetters (tupleList b y e)).length = letterCount b y e := by
  rw [newLetters_tuple, List.length_flatten, List.map_ofFn, List.sum_ofFn, letterCount]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Function.comp_apply, List.length_map]
  rcases e v with k | k <;> exact List.length_ofFn

/-- **The letters of the given theory.** -/
theorem oldLetters_tuple (e : Fin n → b.Index ⊕ y.Index) : oldLetters (tupleList b y e) =
    placed fun v =>
      (Sum.elim (bulkWord κ ∘ b.core.word) (defectWord ∘ y.core.word) (e v)).letters := by
  rw [tupleList, oldLetters_placed]
  exact congrArg placed (funext fun v => (letters_core b y (e v)).symm)

/-! ### Sources in front -/

/-- The words in the theory with more fields: the words of the bulk and of the wall and the source,
the word `f` on the wall. -/
def bigWord : b.Index ⊕ (y.Index ⊕ Unit) → JetWord ((ι ⊕ Bool) ⊕ κ) (h+0) :=
  Sum.elim (bulkWord κ ∘ (bulkLift b).word) (defectWord ∘ Sum.elim (wallLift y).word
    fun _ => ⟨1, one_pos, fun _ => .inl (.inr true, 0), fun _ => 1⟩)

/-- **The vertices on the wall.** -/
theorem marked_front {β γ : Type} (c : ℕ) (e : Fin (n+1) → β ⊕ γ) :
    marked (frontTuple c e) = sourceMarks (marked e) c := by
  induction c with
  | zero =>
    refine Finset.filter_congr fun v _ => ?_
    change ((e v).map id Sum.inl).isRight = true ↔ (e v).isRight = true
    rcases e v with k | k <;> rfl
  | succ c ih =>
    ext v
    refine Fin.cases ?_ (fun v => ?_) v
    · exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (Finset.mem_insert_self _ _)
    · rw [sourceMarks, mem_leafMarks, ← ih]
      simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl

/-- **The letters of the tuple with sources.** -/
theorem letters_front (c : ℕ) (e : Fin (n+1) → b.Index ⊕ y.Index) :
    (placed fun v => (bigWord b y (frontTuple c e v)).letters) =
      sourcesFirst c ((tupleList b y e).map (Placed.map bigLabel)) := by
  induction c with
  | zero =>
    rw [sourcesFirst, tupleList, ← placed_map]
    refine congrArg placed (funext fun v => ?_)
    refine Eq.trans ?_ (letters_lift b y (e v))
    change (bigWord b y ((e v).map id .inl)).letters = _
    rcases e v with k | k <;> rfl
  | succ c ih =>
    have h1 {N : ℕ} (K₀ : List (((ι ⊕ Bool) ⊕ κ) × MvPolynomial (Fin (h+0)) ℂ))
        (K : Fin (N+1) → List (((ι ⊕ Bool) ⊕ κ) × MvPolynomial (Fin (h+0)) ℂ)) :
        placed (Fin.cons K₀ K : Fin (N+2) → _) =
          (K₀.map fun p => ⟨0, p.1, p.2⟩) ++ (placed K).map Placed.next := by
      rw [placed, List.ofFn_succ, List.flatten_cons, placed, List.map_flatten, List.map_ofFn]
      refine congrArg₂ (· ++ ·) rfl
        (congrArg List.flatten (congrArg List.ofFn (funext fun v => ?_)))
      rw [Fin.cons_succ, Function.comp_apply, List.map_map]
      rfl
    have h2 : (bigWord b y (.inr (.inr ()))).letters = [(sourceLabel ι κ, 1)] :=
      letters_defectWord _
    rw [sourcesFirst, ← ih]
    refine Eq.trans (congrArg placed (funext (Fin.cases (motive := fun v =>
      (bigWord b y (frontTuple (c+1) e v)).letters = (Fin.cons _ (fun v =>
        (bigWord b y (frontTuple c e v)).letters) : Fin (n+c+2) → _) v)
          h2 fun v => rfl))) (h1 _ _)

/-! ### The coefficient -/

variable (G : PairingData ι (h+0) (t+1)) (A : PairingData κ h t)

/-- The letters `e` are even. -/
theorem degree_lift (i : b.Index ⊕ y.Index) :
    (bigWord b y (i.map id .inl)).degree (Sum.elim G.withStep.odd A.odd) =
      (Sum.elim (bulkWord κ ∘ b.core.word) (defectWord ∘ y.core.word) i).degree
        (Sum.elim G.odd A.odd) := by
  have h1 : (bigWord b y (i.map id .inl)).letters =
      (stepLetters b y i).map (Prod.map bigLabel id) := by
    rw [← letters_lift]
    rcases i with k | k <;> rfl
  rw [JetWord.degree_letters, JetWord.degree_letters, h1, letters_core]
  exact countP_oldLetters (by rintro (a | a) <;> rfl) rfl _

/-- **The coefficient of the tuple with sources.** -/
theorem collect_front [Ring R] [Algebra ℂ R] (j : ℂ) (c : ℕ) (e : Fin (n+1) → b.Index ⊕ y.Index) :
    collect (JetWord.degree (Sum.elim G.withStep.odd A.odd) ∘ bigWord b y ∘
        frontTuple c e)
      (Sum.elim (bulkLift b).parity ((wallLift y).add (source ι κ R h t j)).parity ∘
        frontTuple c e)
      (Sum.elim (bulkLift b).coeff ((wallLift y).add (source ι κ R h t j)).coeff ∘
        frontTuple c e) Finset.univ =
      (leafSign h t * j)^c • collect (JetWord.degree (Sum.elim G.odd A.odd) ∘
        Sum.elim (bulkWord κ ∘ b.core.word) (defectWord ∘ y.core.word) ∘ e)
          (Sum.elim b.core.parity y.core.parity ∘ e) (Sum.elim b.core.coeff y.core.coeff ∘ e)
            Finset.univ := by
  induction c with
  | zero =>
    have h1 {f f' g g' : Fin (n+1) → ℕ} {r r' : Fin (n+1) → R} (hf : f = f') (hg : g = g')
        (hr : r = r') : collect f g r Finset.univ = collect f' g' r' Finset.univ := by
      rw [hf, hg, hr]
    rw [pow_zero, one_smul]
    refine h1 (funext fun v => degree_lift b y G A (e v)) (funext fun v => ?_)
      (funext fun v => ?_)
    · change Sum.elim _ _ ((e v).map id Sum.inl) = Sum.elim _ _ (e v)
      rcases e v with k | k <;> rfl
    · change Sum.elim _ _ ((e v).map id Sum.inl) = Sum.elim _ _ (e v)
      rcases e v with k | k <;> rfl
  | succ c ih =>
    refine (collect_cons _ _ _).trans ?_
    change (-1 : ℂ)^(0 * _) • (((leafSign h t * j) • (1 : R)) * _) = _
    rw [zero_mul, pow_zero, one_smul, smul_mul_assoc, one_mul, pow_succ']
    exact (congrArg _ ih).trans (smul_smul _ _ _)

end Defect.Intrinsic.Wall

end HTProof.Pairing
end
