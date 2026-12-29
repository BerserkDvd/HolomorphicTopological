module

public import HTProof.Fields.Wall.PureWords
public import HTProof.Fields.Wall.Transfer

/-!
# The anomaly of the sums for a wall

Layer D, for statement D13 of `SPEC.md`. In the theory with the additional letters `e` and `f` let
the test function of `e` be `plateau L j m k`, and take the difference of the actions of statement
D12 for the test fields `(φ, ψ, plateau)` and `(0, 0, plateau)` (`Quantity.difference`). For `k → ∞`
it tends to the action for a wall, and the difference of the anomalies tends to the anomaly
(`Quantity.limit`).

In statement D12 the anomaly is minus the coefficient of a new odd parameter `θ` in the action at
the couplings shifted by `θ` times the vector field, where `θ` is on the right of its coefficient.
In the limit one obtains the same formula for the sums for the wall (`step_variation`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Pairing Pairing.Operator TensorProduct Koszul OddExtension Filter Topology
open Pairing.Operator.PairingData Pairing.Defect Pairing.Defect.Intrinsic
open Pairing.Defect.Intrinsic.Wall
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t : ℕ} {P : Parameters R} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

namespace Quantity

variable (q : Quantity) (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) {L : ℝ}
  (hL : 0 < L) (m j : ℂ)

/-- The test field of the theory with the additional letters: the component of `e` is the function
`plateau`, and the component of `f` is zero. -/
def plateauTest (k : ℕ) : TestField G.withStep.odd (h+0) (t+1) σ (Option J) :=
  liftedTest φ (plateau L j m k) (plateau_smooth hL m j k) (plateau_compact m j k)

/-- The action, or the anomaly, of the theory with the additional letters, minus the part which
contains only the test function of `e`. -/
def difference (k : ℕ) (g : G.withStep.SpaceAt P (h+0+(t+1))) (δ : FiniteCoupling G.withStep A P) :
    Response σ R :=
  q.coupling (plateauTest φ hL m j k) (padTest ψ) g δ L -
    q.coupling (plateauTest (σ := σ) (J := J) (.zero G.odd) hL m j k)
      (padTest (σ := σ) (J := J) (.zero A.odd)) g δ L

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
  (X : StepCoupling G A P)

include hG hA hd in
/-- **The action for a wall is the limit of actions of statement D12**, and the anomaly is the limit
of anomalies. -/
theorem limit {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℂ W] (p : Response σ R →ₗ[ℂ] W) {N : ℕ}
    (hN : Finite.vertexBound P X.bulkWords.core ≤ N) :
    Tendsto (fun k => p (q.difference φ ψ hL m j k X.bulk (X.wall j))) atTop
      (𝓝 (p (q.wall φ ψ P.hbar X.bulkWords.core (X.bulkWords.step m j)
        (X.wallWords.coreAt m) N L))) := by
  let M := max N (Finite.vertexBound P (bulkLift X.bulkWords))
  rw [← q.wall_stable φ ψ P.hbar hL _ X.bulk_small (X.presents_coreAt m).small hN
    (le_max_left N _ : N ≤ M)]
  refine (q.transfer φ ψ m j hL p hG hA hd X.bulk_homogeneous X.bulk_small X.wall_homogeneous
    X.wall_small (le_max_right N _)).congr fun k => congrArg p (Eq.symm ?_)
  have h1 (x : Bool) : (plateauTest φ hL m j k).SameOn (plateauTest (.zero G.odd) hL m j k)
      (.inr x) := by
    refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩ <;>
      cases x <;> cases i <;> rfl
  exact StepCoupling.difference_core h1 _ _ q hG hA hd X j hL (le_max_right N _)

end Quantity

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
  (X : StepCoupling G A P) (m j : ℂ) {L : ℝ} (hL : 0 < L)

include hG hA hd hL in
/-- **The anomaly of the sums for a wall** is minus the coefficient of the new odd parameter `θ` in
the action for the couplings `Y`, if `Y` are the couplings `X` of the theory with the additional
letters, shifted by `θ` times its vector field. -/
theorem Pairing.Defect.Intrinsic.Wall.step_variation {Y : StepCoupling G A P.extend}
    (h1 : Y.bulk = G.withStep.shiftCoupling P X.bulk (X.bulkEta hG))
    (h2 : Y.wall j = (X.wall j).shift (X.wallEta hd j))
    (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) {N N' : ℕ}
    (hN : Finite.vertexBound P X.bulkWords.core ≤ N)
    (hN' : Finite.vertexBound P.extend Y.bulkWords.core ≤ N') :
    Quantity.anomaly.wall φ ψ P.hbar X.bulkWords.core (X.bulkWords.step m j)
        (X.wallWords.coreAt m) N L =
      -(coeff P.parity).lTensor _ (Quantity.value.wall φ ψ P.extend.hbar Y.bulkWords.core
        (Y.bulkWords.step m j) (Y.wallWords.coreAt m) N' L) := by
  have h3 (k : ℕ) : Quantity.anomaly.difference φ ψ hL m j k X.bulk (X.wall j) =
      -(coeff P.parity).lTensor _
        (Quantity.value.difference φ ψ hL m j k Y.bulk (Y.wall j)) := by
    have h4 (φ ψ) := Quantity.coupling_variation (σ := σ) (J := Option J) φ ψ
      (PairingData.withStep_compatible hG) hA hd one_pos X.bulk (X.wall j) hL
    rw [Quantity.difference, h4, h4, ← neg_sub', ← map_sub, h1, h2]
    rfl
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun p => ?_)
  rw [map_sub, sub_eq_zero]
  refine tendsto_nhds_unique (Quantity.anomaly.limit φ ψ hL m j hG hA hd X p hN) ?_
  have h6 := Quantity.value.limit φ ψ hL m j hG hA hd Y (-(p ∘ₗ (coeff P.parity).lTensor _)) hN'
  refine (h6.congr fun k => ?_).trans_eq ?_
  · rw [h3, map_neg]
    rfl
  · rw [map_neg]
    rfl

end HTProof
end
