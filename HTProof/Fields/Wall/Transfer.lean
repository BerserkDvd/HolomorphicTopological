module

public import HTProof.Fields.Wall.SourceSums

/-!
# The sums over graphs for a wall as limits of sums of statement D12

Layer F, for statement D13 of `SPEC.md`. In the theory with the additional letters `e` and `f` let
the test function of `e` be `plateau L j m k`. By `SourceSums.lean` the difference of the actions
for the test fields `(φ, ψ, plateau)` and `(0, 0, plateau)` is a sum over the graphs of the given
theory in which every letter `P(∂) e` gives a function of the position of its vertex. For `k → ∞`
this function tends to `P(0) (m + ½ j sign u)`, where `u` is the height. So a word of the bulk with
letters `e` gets the step function `StepFamily.step m j`. On the wall the letters of a word give a
number, which is put into its coefficient (`StepFamily.coreAt m`). Therefore the differences tend to
the action for the wall. The same holds for the anomaly (`Quantity.transfer`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Pairing Pairing.Operator TensorProduct Koszul Filter Topology
open Pairing.Operator.PairingData Pairing.Defect Pairing.Defect.Intrinsic
open Pairing.Defect.Intrinsic.Wall
open scoped Classical

/-- The value of the letters `e` of a word for a constant function `e = c`. -/
theorem Pairing.StepWord.lettersValue_eq {ν : Type} {H : ℕ} (x : StepWord ν H) (c : ℂ) :
    Quantity.lettersValue (List.ofFn x.jet) c = x.value c := by
  rw [Quantity.lettersValue, List.map_ofFn, List.prod_ofFn]
  rfl

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t : ℕ}
  [Ring R] [Algebra ℂ R] {P : Parameters R} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

/-- The words with the value of the letters `e` for `e = z` are copies of the words without these
letters. -/
theorem Pairing.StepFamily.coreAt_isCopy {ν : Type} {H : ℕ} (b : StepFamily ν H R) (z : ℂ) :
    (b.coreAt z).IsCopy b.core id fun k => (b.word k).value z :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

namespace Quantity

variable (q : Quantity) (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J)
  (m j : ℂ) {L : ℝ} (hL : 0 < L) {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℂ W] (p : Response σ R →ₗ[ℂ] W)

include hL

/-- **The letters become step functions.** -/
theorem letters_limit (ℏ : R) (b : StepFamily ι (h+0) R) (y : StepFamily (Label ι κ 0) h R)
    (hd : 0 < h+t) (N : ℕ) :
    Tendsto (fun k => p (q.letters φ ψ ℏ b y j (plateau L j m k) N L)) atTop
      (𝓝 (p (q.wall φ ψ ℏ b.core (b.step m j) (y.coreAt m) N L))) := by
  -- the step functions and the numbers of the words
  let J : b.core.Index ⊕ y.core.Index → Bool → ℂ :=
    Sum.elim (b.step m j) fun k _ => (y.word k).value m
  -- the graphs on the wall
  have h1 : graphSum (theory G.odd A 0) (test G.odd A φ ψ) ℏ y.core (fun _ e d =>
        (∏ v : Fin d.size, lettersValue (tupleLetters (wallLetters y) e v) m) * q.smooth L d)
          (q.order (h+t)) N =
      graphSum (theory G.odd A 0) (test G.odd A φ ψ) ℏ (y.coreAt m) (fun _ _ => q.smooth L)
        (q.order (h+t)) N := by
    refine (graphSum_copy _ _ ℏ _ (y.coreAt_isCopy m) (fun n e d hs => ?_) N).symm
    refine Eq.trans ?_ (sum_copyFactor (K := y.Index) _ e fun _ => q.smooth L d).symm
    rw [hs]
    refine congrArg (· * q.smooth L d) (Finset.prod_congr rfl fun v _ => ?_)
    rw [tupleLetters, dite_eq_left v.isLt]
    exact (y.word (e v)).lettersValue_eq m
  -- the graphs with vertices of both kinds
  have h2 : mixedSum φ ψ ℏ b.core y.core (fun _ e => q.stepDiagram (tupleSteps J e) L)
        (q.orientation h t 0 1) N =
      mixedSum φ ψ ℏ b.core (y.coreAt m) (fun _ e => q.stepDiagram
        (tupleSteps (Sum.elim (b.step m j) fun _ _ => 1) e) L) (q.orientation h t 0 1) N := by
    refine (mixedSum_copy φ ψ ℏ _ (.refl b.core) (y.coreAt_isCopy m) (fun n e d hs => ?_) N).symm
    have h3 : IsSplitting (Sum.map id id) (Sum.elim (fun _ => 1) fun k => (y.word k).value m)
        (Sum.elim (b.step m j) fun _ _ => 1) J :=
      .sum (fun a r => by simp) fun a r => by simp
    exact q.stepDiagram_sum hL d (by rw [hs]; exact h3.combination e)
  rw [wall_eq, ← h1, ← h2, map_add, map_add]
  simp only [letters, map_add]
  -- the inclusion of the wall
  let A₀ : Space h t →L[ℝ] Space (h+0) (t+1) :=
    (Pairing.Defect.split h t 0 1).symm.toContinuousLinearMap.comp (.inl ℝ _ _)
  refine ((graphSum_limit G φ ℏ b.core _ N (fun n e d => q.graph_letters m j hL _
    (fun v r => ?_) d) p).add (graphSum_limit _ _ ℏ y.core _ N (fun n e d => q.plane_letters m j hL
      _ hd (A := A₀) (fun x => Fin.append_right (n := 1) x.2 0 0) d) p)).add
        (mixedSum_limit φ ψ ℏ b.core y.core _ N (fun n e d hs => ?_) p)
  · unfold tupleSteps tupleLetters
    split
    exacts [((b.word _).lettersValue_eq _).symm, rfl]
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := d
    cases hs
    have h3 (v : Fin (n+1)) (r : Bool) : tupleSteps J e v r = J (e v) r := by
      rw [tupleSteps, dite_eq_left v.isLt]
    have h4 (v : Fin (n+1)) : tupleLetters (Sum.elim (bulkLetters b) (wallLetters y)) e v =
        Sum.elim (bulkLetters b) (wallLetters y) (e v) := dite_eq_left v.isLt
    refine q.diagram_letters m j hL _ _ (fun v hv r => ?_) fun v hv => ?_
    · refine (h3 v r).trans (Eq.trans ?_ (congrArg (lettersValue · _) (h4 v)).symm)
      cases h5 : e v with
      | inl i => exact ((b.word i).lettersValue_eq _).symm
      | inr i => exact (hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5 ▸ rfl⟩)).elim
    · refine (h3 v false).trans (Eq.trans ?_ (congrArg (lettersValue · _) (h4 v)).symm)
      cases h5 : e v with
      | inl i => exact (Bool.false_ne_true (by simpa [h5] using (Finset.mem_filter.mp hv).2)).elim
      | inr i => exact ((y.word i).lettersValue_eq m).symm

/-- **The sum over the graphs for a wall is a limit of sums of statement D12**: of the actions, or
of the anomalies, of the theory with the additional letters for the test fields `(φ, ψ, E)` minus
those for `(0, 0, E)`, where `E` runs through the functions `plateau L j m k`. -/
theorem transfer (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
    {b : StepFamily ι (h+0) R} {y : StepFamily (Label ι κ 0) h R}
    (h1 : (bulkLift b).Homogeneous G.withStep P (h+0+(t+1))) (h2 : (bulkLift b).Small P)
    (h3 : (wallLift y).Homogeneous (theory G.withStep.odd A 0) P (h+t))
    (h4 : SmallOnDefect P (wallLift y)) {N : ℕ} (hN : Finite.vertexBound P (bulkLift b) ≤ N) :
    Tendsto (fun k => p (
        q.family (G := G.withStep) (liftedTest φ (plateau L j m k) (plateau_smooth hL m j k)
          (plateau_compact m j k)) (padTest ψ) P.hbar (bulkLift b)
            ((wallLift y).add (source ι κ R h t j)) N L -
        q.family (G := G.withStep) (liftedTest (σ := σ) (J := J) (.zero G.odd) (plateau L j m k)
          (plateau_smooth hL m j k) (plateau_compact m j k)) (padTest (σ := σ) (J := J)
            (.zero A.odd)) P.hbar (bulkLift b) ((wallLift y).add (source ι κ R h t j)) N L)) atTop
      (𝓝 (p (q.wall φ ψ P.hbar b.core (b.step m j) (y.coreAt m) N L))) := by
  simp only [q.source_sum φ ψ j hG hA hd h1 h2 h3 h4 _ _ hL hN]
  exact q.letters_limit φ ψ m j hL p P.hbar b y hd N

end Quantity
end HTProof
end
