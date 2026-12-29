module

public import HTProof.Fields.Wall.FreeBulk
public import HTProof.Fields.Wall.SortedSources

/-!
# The sums over the graphs on the wall

Layer D, for statement D13 of `SPEC.md`. In the theory with the pair of fields `e` and `f` the
difference of the sums over the graphs with vertices on the wall only for the test fields
`(φ, ψ, E)` and `(0, 0, E)` is the sum over the graphs on the wall of the given theory, where the
test form is multiplied by the restrictions of the functions `P(∂) E` of the letters `P(∂) e` to the
wall (`Quantity.free_wall`).

In the theory on the wall the restrictions of the bulk fields are not paired. So no letter `e` is
paired (`wall_enlarges`). The source, the word `f`, cannot be joined to another vertex, and the test
function of `f` is zero. So the source does not contribute.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul
open Defect.Intrinsic
open Wall (graphSum graphSum_eq tupleSum tupleLetters wallLetters wallPoint)
open Defect (sum_first)
open scoped Classical

variable {ι κ ν μ σ J R : Type} [LinearOrder σ] {H T h t n : ℕ}

/-! ### Sums over all tuples of words -/

section Sums

variable [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]

/-- **The difference of the sums over the graphs for two test fields** `Φ` and `Φ₀`, if the words of
the family `z` do not contribute, and if the difference is known for every tuple of the other
words. -/
theorem graphSum_sub {F' : PairingData μ H T} {F : PairingData ν H T}
    {Φ Φ₀ : TestField F'.odd H T σ (Option J)} {φ : TestField F.odd H T σ J} {ℏ : R} {w : ℕ → ℂ}
    {b : StepFamily ν H R} {i : ν → μ} {e : μ} {z : Family μ H R} {g : TestIntegral H T → ℂ}
    {I : ∀ n : ℕ, (Fin n → b.core.Index) → TestIntegral H T → ℂ}
    (h1 : ∀ {n : ℕ} (Ψ : TestField F'.odd H T σ (Option J)), Ψ = Φ ∨ Ψ = Φ₀ →
      ∀ (a : Fin (n+1) → ((b.lift i e).add z).Index) v k, a v = .inr k →
        IntegralSum.value g (tupleSum F' Ψ ℏ ((b.lift i e).add z) w a) = 0)
    (h2 : ∀ {n : ℕ} (a : Fin (n+1) → b.Index),
      IntegralSum.value g (tupleSum F' Φ ℏ (b.lift i e) w a) =
        IntegralSum.value g (tupleSum F' Φ₀ ℏ (b.lift i e) w a) +
          IntegralSum.value (I (n+1) a) (tupleSum F φ ℏ b.core w a)) (N : ℕ) :
    graphSum F' Φ ℏ ((b.lift i e).add z) (fun _ _ => g) w N -
      graphSum F' Φ₀ ℏ ((b.lift i e).add z) (fun _ _ => g) w N = graphSum F φ ℏ b.core I w N := by
  have h3 {n : ℕ} (Ψ : TestField F'.odd H T σ (Option J)) (hΨ : Ψ = Φ ∨ Ψ = Φ₀) :
      ∑ a : Fin (n+1) → ((b.lift i e).add z).Index,
        IntegralSum.value g (tupleSum F' Ψ ℏ ((b.lift i e).add z) w a) =
      ∑ a : Fin (n+1) → b.Index, IntegralSum.value g (tupleSum F' Ψ ℏ (b.lift i e) w a) := by
    refine Eq.trans ?_ (((sum_first (β := b.Index) (γ := z.Index) (U := fun a =>
      IntegralSum.value g (tupleSum F' Ψ ℏ ((b.lift i e).add z) w a)) fun a ha => ?_).symm.trans
        (Finset.sum_congr rfl fun a _ => ?_)))
    · rfl
    · obtain ⟨v, hv⟩ := ha
      obtain ⟨k, hk⟩ := Sum.isRight_iff.mp hv
      exact h1 Ψ hΨ a v k hk
    · cases n <;> rfl
  rw [graphSum_eq, graphSum_eq, graphSum_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← smul_sub, h3 Φ (.inl rfl), h3 Φ₀ (.inr rfl), ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => sub_eq_of_eq_add' (h2 a))

end Sums

/-! ### The theory on the wall -/

namespace Defect.Intrinsic

variable (G : PairingData ι (h+0) (t+1)) (A : PairingData κ h t)

/-- The theory on the wall with the restrictions of `e` and `f` has the new letter `e`. -/
theorem wall_enlarges : Enlarges (theory G.withStep.odd A 0).odd
    ((theory G.withStep.odd A 0).contraction (n := n)) (theory G.odd A 0).odd
      (theory G.odd A 0).contraction stepWallLabel (.inl (.inr false, 0)) where
  ne := by
    rintro (a | a) h1
    · exact Sum.inl_ne_inr (congrArg Prod.fst (Sum.inl_injective h1))
    · exact Sum.inr_ne_inl h1
  odd_old := by rintro (a | a) <;> rfl
  odd_new := rfl
  coeff_old := by rintro v (a | a) v' (b | b) <;> rfl
  onWall_old _ _ _ _ := Iff.rfl
  coeff_new := by rintro v v' (_ | a | a) <;> exact ⟨rfl, rfl⟩

variable {G A} (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J)
  (E : Space (h+0) (t+1) → ℂ) (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hE' : HasCompactSupport E)

/-- The restriction of a component zero is zero. -/
theorem restrict_component_zero {odd : ι → Bool} (φ : TestField odd (h+0) (t+1) σ J)
    (b : Jet ι 0) (j : J) (hj : φ.fn b.1 j = 0) : (restrict odd h t 0 1 φ).fn b j = 0 := by
  simp only [restrict, hj]
  split
  · exact Normal.trace_zero _
  · rfl

theorem pull_empty : pull h t 0 1 ∅ = ∅ :=
  (congrArg (pull h t 0 1) (Finset.map_empty _).symm).trans (pull_map ∅)

/-- The restrictions of the test fields to the wall have one more component, the restriction of
`E`. -/
theorem wallTest_extends :
    (test G.withStep.odd A (liftedTest φ E hE hE') (padTest ψ)).Extends (test G.odd A φ ψ)
      stepWallLabel (.inl (.inr false, 0)) fun x => E (wallPoint x) where
  fn_some := by rintro (a | a) j <;> rfl
  fn_none := by
    rintro (a | a)
    exacts [restrict_component_zero (liftedTest φ E hE hE') (.inl a.1, a.2) none rfl, rfl]
  forms_some := by rintro (a | a) j <;> rfl
  params_some := by rintro (a | a) j <;> rfl
  fn_new := by
    rintro (_ | j)
    · refine (ite_eq_left ⟨∅, Finset.map_empty _⟩).trans (funext fun x => ?_)
      have h1 : ∀ l : List (Fin 0), l = [] := fun l => by
        cases l with
        | nil => rfl
        | cons a _ => exact a.elim0
      rw [Normal.trace, h1 (Normal.indices _)]
      rfl
    · exact restrict_component_zero (liftedTest φ E hE hE') (.inr false, 0) (some j) rfl
  forms_new := by rintro (_ | j) <;> exact pull_empty
  params_new := by rintro (_ | j) <;> rfl

/-- For the test fields zero only the letters `e` have a value. -/
theorem wallTest_zero : ∀ a ≠ .inl (.inr false, 0), ∀ j, (test G.withStep.odd A
    (liftedTest (σ := σ) (J := J) (.zero G.odd) E hE hE')
      (padTest (σ := σ) (J := J) (.zero A.odd))).fn a j = 0 := by
  rintro (⟨a | _ | _, p⟩ | a) ha j
  · exact restrict_component_zero (liftedTest (.zero G.odd) E hE hE') _ j (by cases j <;> rfl)
  · exact (ha (congrArg (fun p => Sum.inl (Sum.inr false, p)) (Subsingleton.elim _ _))).elim
  · exact restrict_component_zero (liftedTest (.zero G.odd) E hE hE') _ j (by cases j <;> rfl)
  · cases j <;> rfl

/-- **The sums over the graphs with vertices on the wall only**, with the source `f`. The letters
`e` are evaluated on the restriction of `E` to the wall. -/
theorem _root_.HTProof.Quantity.free_wall (q : Quantity) [Fintype σ] [Fintype J] [Ring R]
    [Algebra ℂ R] {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
    (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (ℏ : R)
    (y : StepFamily (Label ι κ 0) h R) (j : ℂ) (E : Space (h+0) (t+1) → ℂ)
    (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hE' : HasCompactSupport E) (w : ℕ → ℂ) {L : ℝ} (hL : 0 < L)
    (hd : 0 < h+t) (N : ℕ) :
    graphSum (theory G.withStep.odd A 0) (test G.withStep.odd A (liftedTest φ E hE hE')
        (padTest ψ)) ℏ ((wallLift y).add (source ι κ R h t j)) (fun _ _ => q.smooth L) w N -
      graphSum (theory G.withStep.odd A 0) (test G.withStep.odd A
        (liftedTest (σ := σ) (J := J) (.zero G.odd) E hE hE') (padTest (σ := σ) (J := J)
          (.zero A.odd))) ℏ ((wallLift y).add (source ι κ R h t j)) (fun _ _ => q.smooth L) w N =
      graphSum (theory G.odd A 0) (test G.odd A φ ψ) ℏ y.core
        (fun _ e => q.wallLetterGraph y j E L e) w N := by
  let W {n : ℕ} (e : Fin n → y.Index) (v : ℕ) (x : Space h t) : ℂ :=
    lettersWeight L j E (tupleLetters (wallLetters y) e v) (wallPoint x)
  have hW {n : ℕ} (e : Fin n → y.Index) (v : ℕ) : BoundedDerivs (W e v) := by
    have h1 (S : List (MvPolynomial (Fin (h+0)) ℂ)) :
        BoundedDerivs fun x : Space h t => lettersWeight L j E S (wallPoint x) := by
      induction S with
      | nil => exact .const 1
      | cons P S ih =>
        have h2 := applyJet_bounded (H := h) P (wall_smooth hE) (wall_compact hE')
        rw [← funext fun x : Space h t => letterWeight_wall hE L j P x] at h2
        exact h2.mul ih
    exact h1 _
  let S {n : ℕ} (e : Fin (n+1) → y.Index) : SlopedFunction (n+1) h t :=
    ∏ v : Fin (n+1), vertexFunction v (withSlope (W e v) (spaceSlope (W e v)))
  have hS {n : ℕ} (e : Fin (n+1) → y.Index) : IsSmooth (S e) :=
    .prod _ fun v _ => .vertexFunction v (hW e v)
  have hM {n : ℕ} (e : Fin (n+1) → y.Index) := onForms_vertices (n := n+1) fun v =>
    withSlope (W e v) (spaceSlope (W e v))
  have hSE {n : ℕ} (e : Fin (n+1) → y.Index) (z : Fin (n+1) → Space h t) : (S e z).fst =
      newWeight (fun x => E (wallPoint x)) (placed fun v => (y.word (e v)).letters) z := by
    refine (vertices_fst (fun v => withSlope (W e v) (spaceSlope (W e v))) z).trans
      (Eq.trans ?_ (newWeight_placed (H := h) _ _ z).symm)
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [withSlope_fst, W]
    unfold tupleLetters
    rw [dite_eq_left v.isLt, lettersWeight]
    simp only [letterWeight_wall hE]
    rfl
  have h1 := wallTest_extends φ ψ E hE hE'
  have h2 := wallTest_zero (σ := σ) (J := J) (G := G) (A := A) E hE hE'
  have hg : TestIntegral.IsLinear (q.smooth L : TestIntegral h t → ℂ) := q.smooth_linear hd hL
  have h3 (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) {n : ℕ}
      (a : Fin (n+1) → ((wallLift y).add (source ι κ R h t j)).Index) (v k) (ha : a v = .inr k) :
      IntegralSum.value (q.smooth L) (tupleSum (theory G.withStep.odd A 0) (test G.withStep.odd A
        (liftedTest φ E hE hE') (padTest ψ)) ℏ ((wallLift y).add (source ι κ R h t j)) w a) =
          0 := by
    rw [value_tupleSum _ _ hg.graphFunction]
    refine listSum_eq_zero _ _ _ ℏ _ hg.graphFunction (x := ⟨v, .inl (.inr true, 0), 1⟩) ?_
      (fun v v' b => ?_) fun i => ?_
    · refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨v, rfl⟩, ?_⟩
      beta_reduce
      rw [ha]
      exact List.mem_map.mpr ⟨(.inl (.inr true, 0), 1), List.mem_ofFn.mpr ⟨(0 : Fin 1), rfl⟩, rfl⟩
    · rcases b with b | b <;> exact ⟨rfl, rfl⟩
    · exact restrict_component_zero (liftedTest φ E hE hE') (.inr true, 0) i (by cases i <;> rfl)
  have h4 (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) :
      let Ψ := test G.withStep.odd A (liftedTest φ E hE hE') (padTest ψ)
      Ψ.fn (.inl (.inr false, 0)) = (fun i => i.elim (fun x => E (wallPoint x)) fun _ => 0) ∧
        Ψ.forms (.inl (.inr false, 0)) = (fun _ => ∅) ∧
          Ψ.params (.inl (.inr false, 0)) = fun _ => ∅ :=
    let h := wallTest_extends φ ψ E hE hE'
    ⟨funext h.fn_new, funext h.forms_new, funext h.params_new⟩
  have h5 := h4 φ ψ
  have h6 := h4 (.zero G.odd) (.zero A.odd)
  have h7 := And.intro (h5.1.trans h6.1.symm)
    (And.intro (h5.2.1.trans h6.2.1.symm) (h5.2.2.trans h6.2.2.symm))
  refine graphSum_sub ?_ (fun a => ?_) N
  · rintro n Ψ (rfl | rfl) a v k ha
    exacts [h3 φ ψ a v k ha, h3 _ _ a v k ha]
  · exact tupleSum_free (wall_enlarges G A) h1 h2 h7 y ℏ a (hS a) (hSE a) hg
      (q.graph_smooth hd hL (hS a) (hM a))

end Defect.Intrinsic

end HTProof.Pairing
end
