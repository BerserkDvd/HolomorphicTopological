module

public import HTProof.Fields.Wall.FreeLetters
public import HTProof.Fields.Wall.LetterSums
public import HTProof.Fields.Wall.TupleValues
public import HTProof.Universal.Wall.LeafAlgebra
public import HTProof.Universal.Wall.SmoothValues

/-!
# Words with letters `e` and without sources

Layer D, for statement D13 of `SPEC.md`. Let the theory `F'` have a new even letter `e` which is not
paired with the letters of the theory `F` and with itself. Take a tuple of words of `F` with letters
`P(∂) e` in front of them. The difference of the sums over the graphs for the test fields `(φ, E)`
and `(0, E)` is the sum over the graphs of `F` for the words without the letters `e`, where the test
form is multiplied by the functions `P(∂) E` of the positions of the vertices (`tupleSum_free`).

For the words of the bulk in the theory with the pair of fields `e` and `f` this is
`Quantity.free_bulk`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul MvPolynomial
open Defect.Intrinsic
open Wall (tupleSum)
open scoped Classical

variable {ν μ σ J R : Type} [LinearOrder σ] {H T n : ℕ}

/-- The product of the functions of the letters `e` for a list of letters which is ordered by the
vertices. -/
theorem newWeight_placed (E : Space H T → ℂ) (x : Fin n → StepWord ν H)
    (z : Fin n → Space H T) : newWeight E (placed fun v => (x v).letters) z =
      ∏ v, ((List.ofFn (x v).jet).map fun P => applyJet P E (z v)).prod := by
  rw [newWeight, placed, List.map_flatten, List.prod_flatten, List.map_map, List.map_ofFn,
    List.prod_ofFn]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Function.comp_apply, StepWord.letters, List.map_append, List.map_map, List.prod_append]
  refine (congrArg₂ (· * ·) rfl (List.prod_eq_one fun c hc => ?_)).trans (mul_one _)
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc
  rfl

variable [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R] {F' : PairingData μ H T}
  {F : PairingData ν H T} {i : ν → μ} {e : μ}
  (hF : Enlarges F'.odd (F'.contraction (n := n+1)) F.odd F.contraction i e)
  {Φ Φ₀ : TestField F'.odd H T σ (Option J)} {φ : TestField F.odd H T σ J} {E : Space H T → ℂ}
  (h1 : Φ.Extends φ i e E) (h2 : ∀ a ≠ e, ∀ j, Φ₀.fn a j = 0)
  (h3 : Φ.fn e = Φ₀.fn e ∧ Φ.forms e = Φ₀.forms e ∧ Φ.params e = Φ₀.params e)
include hF h1 h2 h3

/-- **A tuple of words with letters `e` in front.** The function `S` of the positions is the product
of the functions `P(∂) E` for the letters `P(∂) e`. -/
theorem tupleSum_free (b : StepFamily ν H R) (ℏ : R) {w : ℕ → ℂ} (t : Fin (n+1) → b.Index)
    {S : SlopedFunction (n+1) H T} (hS : IsSmooth S)
    (hE : ∀ z, (S z).fst = newWeight E (placed fun v => (b.word (t v)).letters) z)
    {g g' : TestIntegral H T → ℂ} (hg : TestIntegral.IsLinear g)
    (hg' : (TestIntegral.graphFunction w g').Agree ((TestIntegral.graphFunction w g).weighted S)) :
    IntegralSum.value g (tupleSum F' Φ ℏ (b.lift i e) w t) =
      IntegralSum.value g (tupleSum F' Φ₀ ℏ (b.lift i e) w t) +
        IntegralSum.value g' (tupleSum F φ ℏ b.core w t) := by
  have h4 : (TestIntegral.graphFunction w g : GraphFunction (n+1) H T).Linear := hg.graphFunction
  have h5 : (placed fun v => ((b.lift i e).word (t v)).letters) =
      (placed fun v => (b.word (t v)).letters).map (Placed.map fun a => a.elim e i) := by
    rw [← placed_map]
    exact congrArg placed (funext fun v => (b.word (t v)).letters_toWord i e)
  have h6 : JetWord.degree F'.odd ∘ (b.lift i e).word ∘ t =
      JetWord.degree F.odd ∘ b.core.word ∘ t :=
    funext fun v => by
      refine (JetWord.degree_letters _ _).trans (Eq.trans ?_ (JetWord.degree_letters _ _).symm)
      refine (congrArg _ ((b.word (t v)).letters_toWord i e)).trans
        ((countP_oldLetters hF.odd_old hF.odd_new _).trans ?_)
      rw [(b.word (t v)).letters_word]
      rfl
  have h7 (Ψ : TestField F'.odd H T σ (Option J)) :
      IntegralSum.value g (tupleSum F' Ψ ℏ (b.lift i e) w t) = listSum Ψ F'.contraction
        (TestIntegral.graphFunction w g) (fun _ => True) ℏ
          (collect (JetWord.degree F.odd ∘ b.core.word ∘ t) (b.parity ∘ t) (b.coeff ∘ t)
            Finset.univ)
            ((placed fun v => (b.word (t v)).letters).map (Placed.map fun a => a.elim e i)) := by
    refine (value_tupleSum F' Ψ h4 ℏ (b.lift i e) t).trans ?_
    rw [h5, h6]
    rfl
  have h8 := value_tupleSum F φ ((h4.weighted hS).congr
    fun m s r E q a ha => (hg' m s r E q ha).symm) ℏ b.core t
  have h9 : oldLetters (placed fun v => (b.word (t v)).letters) =
      placed fun v => (b.core.word (t v)).letters := by
    rw [oldLetters_placed]
    exact congrArg placed (funext fun v => (b.word (t v)).letters_word)
  refine Eq.trans ?_ (congrArg₂ (· + ·) (h7 Φ₀).symm h8.symm)
  rw [h7, ← sub_eq_iff_eq_add', listSum_sub _ h4 h2 fun a ha => by
    obtain rfl := not_not.mp ha; exact h3]
  refine (listSum_free hF h1 h4 _ ℏ _).trans
    ((listSum_congr _ _ _ _ _ ?_ _).trans (by rw [h9]; rfl))
  intro m s r E' q a ha
  rw [hg' m s r E' q ha, GraphFunction.weighted]
  simp only [hE]

omit hF h1 h2 h3

/-! ### Words of the bulk -/

/-- The theory with the pair of fields `e` and `f` has the new letter `e`, if one leaves out the
letter `f`. -/
theorem Operator.PairingData.withStep_contraction (G : PairingData ν H T) :
    Enlarges G.withStep.odd (G.withStep.contraction (n := n)) G.odd G.contraction .inl
      (.inr false) where
  ne _ := Sum.inl_ne_inr
  odd_old _ := rfl
  odd_new := rfl
  coeff_old _ _ _ _ := rfl
  onWall_old _ _ _ _ := Iff.rfl
  coeff_new _ _ a := by cases a <;> exact ⟨rfl, rfl⟩

open Wall (tupleLetters bulkLetters)

/-- **The sum over the graphs for a tuple of words of the bulk without sources.** The letters `e`
are evaluated on `E`. The sum for the test field `(0, E)` contains the graphs in which only letters
`e` are free. -/
theorem _root_.HTProof.Quantity.free_bulk (q : Quantity) {ι σ J R : Type} [LinearOrder σ]
    [Fintype σ] [Fintype J] {h t : ℕ} [Ring R] [Algebra ℂ R] {G : PairingData ι (h+0) (t+1)}
    (φ : TestField G.odd (h+0) (t+1) σ J) (ℏ : R) (b : StepFamily ι (h+0) R)
    (E : Space (h+0) (t+1) → ℂ) (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hE' : HasCompactSupport E)
    (w : ℕ → ℂ) {n : ℕ} {L : ℝ} (hL : 0 < L) (e : Fin (n+1) → b.Index) :
    IntegralSum.value (q.smooth L)
        (tupleSum G.withStep (liftedTest φ E hE hE') ℏ (bulkLift b) w e) =
      IntegralSum.value (q.smooth L) (tupleSum G.withStep
          (liftedTest (σ := σ) (J := J) (.zero G.odd) E hE hE') ℏ (bulkLift b) w e) +
        IntegralSum.value (q.bulkLetterGraph b 0 E L e) (tupleSum G φ ℏ b.core w e) := by
  have hd : 0 < h+0+(t+1) := by omega
  have hS := lettersAt_smooth (n := n+1) L hE hE' (tupleLetters (bulkLetters b) e)
  have hSE (z) : (lettersAt L 0 E (tupleLetters (bulkLetters b) e) z).fst =
      newWeight E (placed fun v => (b.word (e v)).letters) z := by
    refine (lettersAt_fst L 0 E _ z).trans (Eq.trans ?_ (newWeight_placed E _ z).symm)
    refine Finset.prod_congr rfl fun v _ => ?_
    unfold tupleLetters
    rw [dite_eq_left v.isLt, lettersWeight]
    simp only [letterWeight_smooth]
    rfl
  have h1 : (liftedTest φ E hE hE').Extends φ .inl (.inr false) E := by
    constructor <;> (try rintro (_ | j)) <;> intros <;> rfl
  have h2 : ∀ a ≠ .inr false, ∀ j, (liftedTest (σ := σ) (J := J) (.zero G.odd) E hE hE').fn a j =
      0 := by
    rintro (a | _ | _) ha (_ | j)
    exacts [rfl, rfl, (ha rfl).elim, (ha rfl).elim, rfl, rfl]
  have h3 : (liftedTest φ E hE hE').fn (.inr false) =
      (liftedTest (σ := σ) (J := J) (.zero G.odd) E hE hE').fn (.inr false) := by
    funext j
    cases j <;> rfl
  exact tupleSum_free G.withStep_contraction h1 h2 ⟨h3, rfl, rfl⟩ b ℏ e hS hSE
    (q.smooth_linear hd hL)
      (q.graph_smooth hd hL hS (onForms_letters L 0 E (tupleLetters (bulkLetters b) e)))

end HTProof.Pairing
end
