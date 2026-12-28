module

public import HTProof.Fields.Wall.FreeBulk
public import HTProof.Fields.Wall.FreeWallSums
public import HTProof.Fields.Wall.MixedVertices
public import HTProof.Fields.Wall.SortedSources
public import HTProof.Fields.Wall.SourcesTheorem
public import HTProof.Fields.Wall.StepFamilies
public import HTProof.Fields.Wall.WallSums

/-!
# Integrating out the additional letters

Layer F, for statement D13 of `SPEC.md`. The theory with the additional letters `e` and `f` and with
the source on the wall is compared with the given theory. Take the difference of the action for the
test fields `(φ, ψ, E)` and for `(0, 0, E)`, where `E` is the test function of `e`. It is the sum
over the graphs of the given theory in which every letter `P(∂) e` gives the function `letterWeight`
of the position of its vertex. The same holds for the anomaly (`Quantity.source_sum`).

For the proof the sums are written as sums over tuples of words. In a graph with vertices of both
kinds any number of vertices can be sources. These are leaves, which are joined to letters `e`. They
are put in front (`sum_sources`), and the sum over their number is known for every tuple of words of
the given theory (`Quantity.sources_both`, `Quantity.sources_bulk`). If this is a tuple of words of
the bulk, the graphs without sources have vertices in the bulk only (`Quantity.free_bulk`). For the
graphs with all vertices on the wall see `Quantity.free_wall`.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Pairing Pairing.Operator TensorProduct Koszul
open Pairing.Operator.PairingData Pairing.Defect Pairing.Defect.Intrinsic
open Pairing.Defect.Intrinsic.Wall
open Graph.Defect.Intrinsic (Series Diagram)
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t : ℕ}
  [Ring R] [Algebra ℂ R] {P : Parameters R} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

namespace Quantity

variable (q : Quantity) (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J)
  (ℏ : R) (b : StepFamily ι (h+0) R) (y : StepFamily (Label ι κ 0) h R) (j : ℂ)

/-! ### The tuples with sources -/

section Tuples

variable (E : Space (h+0) (t+1) → ℂ) (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hE' : HasCompactSupport E)
  {L : ℝ}

/-- A tuple of entries of only one kind does not contribute. -/
theorem liftedTuple_zero {n : ℕ} {e : Fin (n+1) → b.Index ⊕ (y.Index ⊕ Unit)}
    (he : (∀ v, (e v).isRight) ∨ ∀ v, (e v).isLeft) :
    q.liftedTuple φ ψ ℏ b y j E hE hE' L e = 0 := by
  have key (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) :=
    mixedTuple_zero (G := G.withStep) (liftedTest φ E hE hE') (padTest ψ) ℏ (bulkLift b)
      ((wallLift y).add (source ι κ R h t j)) (q.orientation h t 0 1) he
  rw [liftedTuple, key, key, map_zero, sub_zero]

variable (hL : 0 < L)

include hL

/-- **A tuple of words of the bulk** with any number of sources in front. The graphs without sources
have vertices in the bulk only and belong to another sum. So they are subtracted on the right. -/
theorem sources_only {n : ℕ} (e : Fin (n+1) → b.Index) {C : ℕ}
    (hC : letterCount b y (Sum.inl ∘ e) ≤ C) :
    ∑ c ∈ Finset.range (C+1), (c.factorial : ℂ)⁻¹ •
        q.liftedTuple φ ψ ℏ b y j E hE hE' L (n := c+n) (withFront c (Sum.inl ∘ e)) =
      IntegralSum.value (q.bulkLetterGraph b j E L e)
        (tupleSum G φ ℏ b.core (q.order (h+0+(t+1))) e) -
      (IntegralSum.value (q.smooth L) (tupleSum G.withStep (liftedTest φ E hE hE') ℏ (bulkLift b)
          (q.order (h+0+(t+1))) e) -
        IntegralSum.value (q.smooth L) (tupleSum G.withStep
          (liftedTest (σ := σ) (J := J) (.zero G.odd) E hE hE') ℏ (bulkLift b)
            (q.order (h+0+(t+1))) e)) := by
  refine (Finset.sum_range_succ' _ _).trans ((congrArg (_ + ·) ?_).trans ((add_zero _).trans
    (eq_sub_of_add_eq' ?_)))
  · rw [q.liftedTuple_zero φ ψ ℏ b y j E hE hE' (.inr ((withFront_forall
      (q := fun a => a.isLeft)).mpr ⟨fun h => h.false.elim, fun i => rfl⟩)), smul_zero]
  · exact (congrArg (· + _) (sub_eq_iff_eq_add'.mpr (q.free_bulk φ ℏ b E hE hE' _ hL e))).trans
      (q.sources_bulk φ ψ ℏ b y j E hE hE' hL e hC)

/-- The term of a tuple does not depend on the order of its entries. -/
theorem liftedTuple_perm (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
    (h1 : (bulkLift b).Homogeneous G.withStep P (h+0+(t+1)))
    (h2 : (wallLift y).Homogeneous (theory G.withStep.odd A 0) P (h+t)) {n : ℕ}
    (e : Fin (n+1) → b.Index ⊕ (y.Index ⊕ Unit)) (π : Equiv.Perm (Fin (n+1))) :
    q.liftedTuple φ ψ P.hbar b y j E hE hE' L (e ∘ π) =
      q.liftedTuple φ ψ P.hbar b y j E hE hE' L e := by
  have key (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) :=
    mixedTuple_perm G.withStep A P.hbar (withStep_compatible hG) hA hd (liftedTest φ E hE hE')
      (padTest ψ) q one_pos h1 (h2.add (source_homogeneous j)) e π hL
  exact congrArg₂ (· - ·) (key φ ψ) (key (.zero G.odd) (.zero A.odd))

end Tuples

/-! ### The sum over all graphs -/

/-- **The additional letters can be integrated out.** Let `E` be the test function of `e`. The
action of the theory with the additional letters for the test field `(φ, ψ, E)` minus the one for
`(0, 0, E)` is the sum over the graphs of the given theory in which the letters `P(∂) e` are the
functions `letterWeight`. The same holds for the anomaly. -/
theorem source_sum (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) {b y}
    (h1 : (bulkLift b).Homogeneous G.withStep P (h+0+(t+1))) (h2 : (bulkLift b).Small P)
    (h3 : (wallLift y).Homogeneous (theory G.withStep.odd A 0) P (h+t))
    (h4 : SmallOnDefect P (wallLift y)) {E : Space (h+0) (t+1) → ℂ} (hE : ContDiff ℝ (⊤ : ℕ∞) E)
    (hE' : HasCompactSupport E) {L : ℝ} (hL : 0 < L) {N : ℕ}
    (hN : Finite.vertexBound P (bulkLift b) ≤ N) :
    q.family (G := G.withStep) (liftedTest φ E hE hE') (padTest ψ) P.hbar (bulkLift b)
        ((wallLift y).add (source ι κ R h t j)) N L -
      q.family (G := G.withStep) (liftedTest (σ := σ) (J := J) (.zero G.odd) E hE hE')
        (padTest (σ := σ) (J := J) (.zero A.odd)) P.hbar (bulkLift b)
        ((wallLift y).add (source ι κ R h t j)) N L = q.letters φ ψ P.hbar b y j E N L := by
  have h5 : 2 ≤ N := (Nat.le_add_left _ _).trans hN
  -- the bound for the number of sources
  let C := N * Finset.univ.sup (Sum.elim (fun k => (b.word k).len) fun k => (y.word k).len) + N
  have hC {n : ℕ} (hn : n < N-2+1) (e : Fin (n+1) → b.Index ⊕ y.Index) :
      letterCount b y e ≤ C := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => Finset.le_sup (f := Sum.elim
      (fun k => (b.word k).len) fun k => (y.word k).len) (Finset.mem_univ (e i))).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ N)
  have key (a a' c c' m m' x z u : Response σ R) (h1 : c - c' = z)
      (h2 : a - a' + (m - m') = x + u) : a + c + m - (a' + c' + m') = x + z + u := by
    rw [← h1, add_right_comm x, ← h2]
    abel
  rw [family_eq, family_eq, letters]
  refine key _ _ _ _ _ _ _ _ _ (q.free_wall φ ψ P.hbar y j E hE hE' _ hL hd N) ?_
  have h6 := sum_sources (N := N-2+1) (C := C+1)
    (T := fun _ e => q.liftedTuple φ ψ P.hbar b y j E hE hE' L e) (by omega)
    (fun _ e π => q.liftedTuple_perm φ ψ b y j E hE hE' hL hG hA hd h1 h3 e π)
    (fun _ e he => q.liftedTuple_zero φ ψ P.hbar b y j E hE hE' (.inl he)) fun n e hn =>
      have h7 (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) :=
        Finite.eval_mixedTuple (G := G.withStep) (liftedTest φ E hE hE') (padTest ψ) P.hbar
          (q.orientation h t 0 1) h2 (h4.add_source j) e (hN.trans (by omega)) fun d hd =>
            q.diagram_zero (mt (d.species one_pos) hd) .id .d hL
      (congrArg₂ (· - ·) (h7 φ ψ) (h7 (.zero _) (.zero _))).trans (sub_zero 0)
  rw [graphSum_eq, graphSum_eq, graphSum_eq, mixedSum_eq, mixedSum_eq, mixedSum_eq,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp only [← smul_sub, ← Finset.sum_sub_distrib]
  refine (congrArg (_ + ·) h6).trans ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [← smul_add, ← smul_add]
  refine congrArg _ ?_
  let S (e : Fin (n+1) → b.Index ⊕ y.Index) := ∑ c ∈ Finset.range (C+1), (c.factorial : ℂ)⁻¹ •
    q.liftedTuple φ ψ P.hbar b y j E hE hE' L (n := c+n) (withFront c e)
  let W (e : Fin (n+1) → b.Index ⊕ y.Index) := Series.eval (q.letterDiagram b y j E L e)
    (Finite.mixedTuple φ ψ P.hbar b.core y.core (q.orientation h t 0 1) e)
  -- the terms of the tuples with a word on the wall agree
  have h7 (e) (he : ∃ v, (e v).isRight) : S e - W e = 0 := by
    obtain ⟨v, hv⟩ := he
    by_cases he : (marked e)ᶜ.Nonempty
    · exact sub_eq_zero.mpr (q.sources_both φ ψ P.hbar b y j E hE hE' hL
        ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩, he⟩ (hC hn e))
    have h8 (i) : (e i).isRight := by
      by_contra hi
      exact he ⟨i, Finset.mem_compl.mpr fun h => hi (Finset.mem_filter.mp h).2⟩
    have h9 : S e = 0 := Finset.sum_eq_zero fun c _ => by
      rw [q.liftedTuple_zero φ ψ P.hbar b y j E hE hE' (.inl ((withFront_forall
        (q := fun a => a.isRight)).mpr ⟨fun _ => rfl, fun i => by rw [Sum.isRight_map, h8]⟩)),
        smul_zero]
    rw [h9, zero_sub, neg_eq_zero]
    exact (congrArg _ (mixedTuple_zero φ ψ P.hbar _ _ _ (.inl h8))).trans (map_zero _)
  -- the difference for a tuple of words of the bulk
  have h8 (e : Fin (n+1) → b.Index) := q.sources_only φ ψ P.hbar b y j E hE hE' hL e (hC hn _)
  have h9 (e : Fin (n+1) → b.Index) : W (Sum.inl ∘ e) = 0 :=
    (congrArg _ (mixedTuple_zero φ ψ P.hbar _ _ _ (.inr fun _ => rfl))).trans (map_zero _)
  have h10 := (Finset.sum_congr rfl fun e _ => (congrArg (S (Sum.inl ∘ e) - ·) (h9 e)).trans
    ((sub_zero _).trans (h8 e))).symm.trans (sum_first (U := fun e => S e - W e) h7)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib S W] at h10
  rw [add_comm]
  exact (sub_eq_sub_iff_add_eq_add.mp h10).symm

end Quantity
end HTProof
end
