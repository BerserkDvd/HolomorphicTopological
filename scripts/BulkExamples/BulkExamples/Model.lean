module

public import BulkExamples.Detectors
public import BulkExamples.Families

/-! A common interface for concrete bulk models. -/

@[expose] public section
noncomputable section
namespace BulkExamples

open HTProof.Pairing Operator

/-- A specific theory, including a proof of nonvanishing in the quotient. -/
structure Model (H T : ℕ) where
  letters : Type
  [finite : Fintype letters]
  G : PairingData letters H T
  F : Alg G.odd H
  nonzero : G.localClass F ≠ 0
  consistent : G.Consistent F

attribute [instance] Model.finite

variable {H T : ℕ} (M : Model H T) {R : Type} [Ring R] [Algebra ℂ R]
  (P : Parameters R) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r)

def Model.coupling := M.G.coupling P M.consistent.homogeneous hr he

/-- Existence and the interaction complex for every allowed coefficient. -/
theorem Model.solve :
    Solution M.G M.consistent.pos M.consistent.compatible P (M.coupling P hr he) :=
  fromDensity M.consistent P hr he

/-- An illustrative coefficient with nonvanishing square. -/
theorem Model.coupling_ne :
    M.coupling (Parameters.truncated 3) (Parameters.coupling_mem 3) rfl ≠ 0 := by
  intro hz
  have h := congrArg (fun t => (LinearMap.mulLeft ℂ (Parameters.coupling 3)).lTensor
    (In M.G.odd H) t) (congrArg Subtype.val hz)
  apply M.nonzero
  apply M.G.class_zero_of_tmul one_ne_zero
  rw [one_smul]
  simpa only [Model.coupling, PairingData.coupling, LinearMap.lTensor_tmul,
    LinearMap.mulLeft_apply, Submodule.coe_zero, map_zero] using h

end BulkExamples
