module

public import HTProof.Fields.Wall.LeafValues
public import HTProof.Fields.Wall.SourceLetters

/-!
# One tuple of words with any number of sources

Layer D, for statement D13 of `SPEC.md`. In the theory with the pair of fields `e` and `f` take a
tuple of words with `c` sources in front of it (`Quantity.liftedTuple`). The sum over all `c`, with
the factors `1/c!`, is the sum over the graphs of the words without the letters `e`, in which every
letter `P(∂) e` gives a function of the position of its vertex: the sum of `P(∂) E` and of `P(0) j`
times the function `jump L` of the height. This holds for the value and for the anomaly, for tuples
with vertices on the wall (`Quantity.sources_both`) and for tuples of words in the bulk
(`Quantity.sources_bulk`). In the second case the sum without sources has bulk vertices only.

The number `j` is the jump of `e`. It is the product of three factors: the number `(-1)^(h+t) j` in
the coefficient of the source, the coefficient `1` of the pair `(f, e)`, and the factor `(-1)^(h+t)`
of a leaf. So `source ι κ R h t j` makes `e` jump by `j`.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Pairing Pairing.Operator TensorProduct Koszul Subword MvPolynomial Graph
open Pairing.Defect Pairing.Defect.Intrinsic Pairing.Defect.Intrinsic.Wall
open Graph.Defect.Intrinsic (Diagram Series)
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] {h t n : ℕ} {G : PairingData ι (h+0) (t+1)}
  {A : PairingData κ h t} (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J)

/-! ### The test fields -/

namespace Pairing.Defect.Intrinsic.Wall

variable (E : Space (h+0) (t+1) → ℂ) (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hE' : HasCompactSupport E)

/-- The test field of the theory with more fields, for the letters of the bulk and of the wall. -/
def ambientStepTest : TestField (Sum.elim G.withStep.odd A.odd) (h+0) (t+1) σ (Option J) :=
  ambientTest G.withStep A (liftedTest φ E hE hE') (padTest ψ)

theorem ambientTest_zero {ν K : Type} {G : PairingData ν (h+0) (t+1)}
    (φ : TestField G.odd (h+0) (t+1) σ K) {ψ : TestField A.odd h t σ K} {i : κ} {j : K}
    (hj : ψ.fn i j = 0) : (ambientTest G A φ ψ).fn (.inr i) j = 0 := by
  funext x
  simp [ambientTest, hj, Normal.extend, Normal.term]

theorem ambientStepTest_extends :
    (ambientStepTest φ ψ E hE hE').Extends (ambientTest G A φ ψ) oldLabel (newLabel ι κ) E where
  fn_some := by rintro (a | a) j <;> rfl
  fn_none := by
    rintro (a | a)
    exacts [rfl, ambientTest_zero (G := G.withStep) (liftedTest φ E hE hE') (ψ := padTest ψ)
      (i := a) (j := none) rfl]
  forms_some := by rintro (a | a) j <;> rfl
  params_some := by rintro (a | a) j <;> rfl
  fn_new := by rintro (_ | j) <;> rfl
  forms_new := by rintro (_ | j) <;> rfl
  params_new := by rintro (_ | j) <;> rfl

theorem ambientStepTest_source (j : Option J) :
    (ambientStepTest φ ψ E hE hE').fn (sourceLabel ι κ) j = 0 := by
  cases j <;> rfl

/-- For the test fields zero only the letters `e` have a value. -/
theorem ambientStepTest_zero {x : (ι ⊕ Bool) ⊕ κ} (hx : x ≠ newLabel ι κ) (j : Option J) :
    (ambientStepTest (.zero G.odd) (.zero A.odd) E hE hE' :
      TestField _ _ _ σ (Option J)).fn x j = 0 := by
  rcases x with (a | _ | _) | a
  · cases j <;> rfl
  · exact (hx rfl).elim
  · exact ambientStepTest_source _ _ E hE hE' j
  · exact ambientTest_zero (G := G.withStep) (liftedTest (.zero G.odd) E hE hE')
      (ψ := padTest (.zero A.odd)) (i := a) (j := j) (by cases j <;> rfl)

end Pairing.Defect.Intrinsic.Wall

namespace Quantity

variable [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R] (q : Quantity) (ℏ : R)
  (b : StepFamily ι (h+0) R) (y : StepFamily (Label ι κ 0) h R) (j : ℂ)
  (E : Space (h+0) (t+1) → ℂ) (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hE' : HasCompactSupport E) {L : ℝ}

/-! ### Tuples with sources -/

/-- The term of a tuple of words with letters `e` and of sources in the theory with the additional
letters, for the test field `(φ, ψ, E)` minus the one for `(0, 0, E)`. -/
def liftedTuple (L : ℝ) {n : ℕ} (e : Fin (n+1) → b.Index ⊕ (y.Index ⊕ Unit)) : Response σ R :=
  Series.eval (q.diagram .id .d L) (Finite.mixedTuple (G := G.withStep) (liftedTest φ E hE hE')
      (padTest ψ) ℏ (bulkLift b) ((wallLift y).add (source ι κ R h t j))
        (q.orientation h t 0 1) e) -
    Series.eval (q.diagram .id .d L) (Finite.mixedTuple (G := G.withStep)
      (liftedTest (σ := σ) (J := J) (.zero G.odd) E hE hE')
      (padTest (σ := σ) (J := J) (.zero A.odd)) ℏ (bulkLift b)
        ((wallLift y).add (source ι κ R h t j)) (q.orientation h t 0 1) e)

variable (G A) in
/-- The coefficient of the words without the letters `e`. -/
def tupleCoeff (e : Fin (n+1) → b.Index ⊕ y.Index) : R :=
  collect (JetWord.degree (Sum.elim G.odd A.odd) ∘
    Sum.elim (bulkWord κ ∘ b.core.word) (defectWord ∘ y.core.word) ∘ e)
      (Sum.elim b.core.parity y.core.parity ∘ e) (Sum.elim b.core.coeff y.core.coeff ∘ e)
        Finset.univ

variable (hL : 0 < L)

include hL in
/-- **The tuple with `c` sources** as a sum over the matchings of a list of letters. -/
theorem liftedTuple_list (e : Fin (n+1) → b.Index ⊕ y.Index) (hu : (marked e)ᶜ.Nonempty) {c : ℕ}
    (hd : 0 < c ∨ (marked e).Nonempty) :
    q.liftedTuple φ ψ ℏ b y j E hE hE' L (n := c+n) (withFront c e) =
      sourcesSum (q.functional h t hL) (ambientStepTest φ ψ E hE hE') j ℏ (tupleCoeff G A b y e)
        (marked e) c (tupleList b y e) 0 := by
  let F := q.functional h t hL
  have h1 : (sourceMarks (marked e) c).Nonempty := by
    cases c with
    | zero => exact hd.resolve_left (lt_irrefl 0)
    | succ c => exact ⟨0, Finset.mem_insert_self _ _⟩
  have h2 : (F.sourceFunction (marked e) c 0).Agree (diagramFunction (q.orientation h t 0 1)
      (q.diagram .id .d L) (sourceMarks (marked e) c)) := by
    have h3 : liftLeaves 0 c = 0 := by
      funext i
      simp [liftLeaves]
    rw [LeafFunctional.sourceFunction, h3, leavesAt_zero]
    exact q.functional_mixed hL (fun b => by rw [map_one]; rfl) h1 (sourceMarks_compl hu c)
  have h3 {N N' : ℕ} (hN : N = N') (φ : TestField G.odd (h+0) (t+1) σ J)
      (ψ : TestField A.odd h t σ J) (e' : Fin (N'+1) → _) :
      Finite.mixedTuple (G := G.withStep) (liftedTest φ E hE hE') (padTest ψ) ℏ (bulkLift b)
        ((wallLift y).add (source ι κ R h t j)) (q.orientation h t 0 1)
          (e' ∘ Fin.cast (congrArg (· + 1) hN)) =
      Finite.mixedTuple (G := G.withStep) (liftedTest φ E hE hE') (padTest ψ) ℏ (bulkLift b)
        ((wallLift y).add (source ι κ R h t j)) (q.orientation h t 0 1) e' := by
    subst hN
    rfl
  have h4 (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) :
      Series.eval (q.diagram .id .d L) (Finite.mixedTuple (G := G.withStep) (liftedTest φ E hE hE')
        (padTest ψ) ℏ (bulkLift b) ((wallLift y).add (source ι κ R h t j)) (q.orientation h t 0 1)
          (withFront c e)) =
      listSum (ambientStepTest φ ψ E hE hE')
        (mixedContraction G.withStep A (sourceMarks (marked e) c))
        (F.sourceFunction (marked e) c 0) (fun _ => True) ℏ ((leafSign h t * j)^c •
          tupleCoeff G A b y e) (sourcesFirst c ((tupleList b y e).map (Placed.map bigLabel))) := by
    refine (congrArg _ ((congrArg (Finite.mixedTuple (G := G.withStep) (liftedTest φ E hE hE')
      (padTest ψ) ℏ (bulkLift b) ((wallLift y).add (source ι κ R h t j)) (q.orientation h t 0 1))
        (withFront_eq c e)).trans (h3 (Nat.add_comm c n) φ ψ _))).trans ?_
    rw [listSum_congr _ _ _ _ _ h2, tupleCoeff, ← collect_front b y G A, ← letters_front]
    exact value_mixedTuple G.withStep A ((F.sourceFunction_linear hu c 0).congr h2) _ _ ℏ _ _ _
      (marked_front c e)
  refine (congrArg₂ (· - ·) (h4 φ ψ) (h4 (.zero G.odd) (.zero A.odd))).trans ?_
  exact listSum_sub _ (F.sourceFunction_linear hu c 0)
    (fun a ha => ambientStepTest_zero E hE hE' ha) (fun a ha => by
      obtain rfl := not_not.mp ha
      refine ⟨?_, ?_, ?_⟩ <;> funext i <;> cases i <;> rfl) ℏ _ _

include hL in
/-- **A tuple of words of both kinds** with any number of sources in front. The sources make `e`
jump by `j`. -/
theorem sources_both {e : Fin (n+1) → b.Index ⊕ y.Index}
    (he : (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty) {C : ℕ} (hC : letterCount b y e ≤ C) :
    ∑ c ∈ Finset.range (C+1), (c.factorial : ℂ)⁻¹ •
        q.liftedTuple φ ψ ℏ b y j E hE hE' L (n := c+n) (withFront c e) =
      Series.eval (q.letterDiagram b y j E L e)
        (Finite.mixedTuple φ ψ ℏ b.core y.core (q.orientation h t 0 1) e) := by
  let F := q.functional h t hL
  rw [Finset.sum_congr rfl fun c _ => congrArg (_ • ·)
    (q.liftedTuple_list φ ψ ℏ b y j E hE hE' hL e he.2 (.inr he.1)), sum_allSources F he.2 j ℏ _
      (ambientStepTest_source φ ψ E hE hE') hE hE' (ambientStepTest_extends φ ψ E hE hE') _
        ((length_tuple b y e).trans_le hC), letterProduct_tuple, oldLetters_tuple]
  have h1 := q.functional_mixed hL (onForms_letters L j E
    (tupleLetters (Sum.elim (bulkLetters b) (wallLetters y)) e)) he.1 he.2
  rw [listSum_congr _ _ _ _ _ h1]
  exact (value_mixedTuple G A ((F.graphFunction_linear he.2 (lettersAt_mem L j hE hE' _)).congr h1)
    φ ψ ℏ b.core y.core e rfl).symm

include hE hE' in
/-- A tuple of words of the bulk, as a sum over the matchings of a list of letters. -/
theorem value_bulkTuple (e : Fin (n+1) → b.Index) :
    IntegralSum.value (q.bulkLetterGraph b j E L e)
        (tupleSum G φ ℏ b.core (q.order (h+0+(t+1))) e) =
      listSum (ambientTest G A φ ψ) (mixedContraction G A ∅) ((q.functional h t hL).graphFunction ∅
        (letterProduct L j E (newLetters (tupleList b y (Sum.inl ∘ e))))) (fun _ => True) ℏ
          (tupleCoeff G A b y (Sum.inl ∘ e)) (oldLetters (tupleList b y (Sum.inl ∘ e))) := by
  let F := q.functional h t hL
  have h1 := q.functional_bulk (n := n) hL
    (onForms_letters L j E (tupleLetters (bulkLetters b) e))
  have hu : ((∅ : Finset (Fin (n+1)))ᶜ).Nonempty :=
    ⟨0, Finset.mem_compl.mpr (Finset.notMem_empty 0)⟩
  have h2 : (F.graphFunction (∅ : Finset (Fin (n+1)))
      (lettersAt L j E (tupleLetters (bulkLetters b) e))).Linear :=
    F.graphFunction_linear hu (lettersAt_mem L j hE hE' _)
  have h3 : letterProduct L j E (newLetters (tupleList b y (Sum.inl ∘ e))) =
      lettersAt L j E (tupleLetters (bulkLetters b) e) :=
    letterProduct_tuple b y (Sum.inl ∘ e) L j E
  refine (value_tupleSum G φ (h2.congr h1) ℏ b.core e).trans ?_
  rw [← listSum_congr _ _ _ _ _ h1, h3, oldLetters_tuple]
  refine (listSum_map φ G.contraction ℏ _ (Φ := ambientTest G A φ ψ) (C' := mixedContraction G A ∅)
    Sum.inl (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_) (fun _ => ⟨rfl, rfl, rfl⟩)
      _).symm.trans ?_
  · exact iff_false_intro fun h => Bool.false_ne_true h.2.1
  · refine congrArg _ ((placed_map Sum.inl _).symm.trans (congrArg placed (funext fun v => ?_)))
    rw [JetWord.letters, List.map_ofFn]
    rfl

include hL in
/-- **A tuple of words of the bulk** with any number of sources in front. The first term is the sum
without sources. Its graphs have bulk vertices only, and the letters `e` are evaluated on `E`. -/
theorem sources_bulk (e : Fin (n+1) → b.Index) {C : ℕ} (hC : letterCount b y (Sum.inl ∘ e) ≤ C) :
    IntegralSum.value (q.bulkLetterGraph b 0 E L e)
        (tupleSum G φ ℏ b.core (q.order (h+0+(t+1))) e) +
      ∑ c ∈ Finset.range C, ((c+1).factorial : ℂ)⁻¹ • q.liftedTuple φ ψ ℏ b y j E hE hE' L
        (n := c+1+n) (withFront (c+1) (Sum.inl ∘ e)) =
      IntegralSum.value (q.bulkLetterGraph b j E L e)
        (tupleSum G φ ℏ b.core (q.order (h+0+(t+1))) e) := by
  let F := q.functional h t hL
  have hD : marked (Sum.inl ∘ e : Fin (n+1) → b.Index ⊕ y.Index) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun _ _ => Bool.false_ne_true
  have hu : (marked (Sum.inl ∘ e : Fin (n+1) → b.Index ⊕ y.Index))ᶜ.Nonempty :=
    ⟨0, by rw [hD]; exact Finset.mem_compl.mpr (Finset.notMem_empty 0)⟩
  have h1 := ambientStepTest_extends φ ψ E hE hE'
  have h2 := sum_allSources F hu j ℏ (tupleCoeff G A b y (Sum.inl ∘ e))
    (ambientStepTest_source φ ψ E hE hE') hE hE' h1 (tupleList b y (Sum.inl ∘ e))
      ((length_tuple b y (Sum.inl ∘ e)).trans_le hC)
  rw [Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    sum_noSources F hu j ℏ _ hE hE' h1, hD] at h2
  rw [q.value_bulkTuple φ ψ ℏ b y _ E hE hE' hL, q.value_bulkTuple φ ψ ℏ b y _ E hE hE' hL, ← h2,
    add_comm, ← hD]
  refine congrArg (· + _) (Finset.sum_congr rfl fun c _ => congrArg (_ • ·) ?_)
  exact q.liftedTuple_list φ ψ ℏ b y j E hE hE' hL (Sum.inl ∘ e) hu (.inl (Nat.succ_pos c))

end Quantity
end HTProof
end
