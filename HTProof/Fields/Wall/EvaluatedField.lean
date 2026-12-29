module

public import HTProof.Fields.Wall.Uniqueness

/-!
# The values of the vector field of the theory with the additional letters

Layer D, for statement D13 of `SPEC.md`. Let `X` be couplings of the theory with the additional
letters `e` and `f`. The vector field of statement D12 at `X` is an interaction with letters `e`,
and has values for `e = z` and `∂e = 0` (`StepCoupling.bulkEtaAt`, `StepCoupling.wallEtaAt`).

* Let the source of `f` make `e` jump by `j`, and let `m` be the mean value of `e`. Consider the
  wall with the coupling `X` at `e = m - j/2` below it, `X` at `e = m + j/2` above it and `X` at
  `e = m` on it. The anomaly is minus the coefficient of a new odd parameter `θ`, on the right, in
  the action, if these three couplings are shifted by `θ` times the values of the vector field
  (`StepCoupling.jump_shift`). This follows from the formula for the anomaly in `Variation.lean`.
* Without a source, for the jump zero, the values for `e = z` are the components of the vector field
  of statement D12 at the values of `X` for `e = z` (`StepCoupling.constant_values`). The component
  in the bulk does not depend on the source (`StepCoupling.bulkEtaAt_eq`). So in the first statement
  the two components in the bulk are the vector fields of the bulk couplings
  (`StepCoupling.jump_variation`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall.StepCoupling

open Operator TensorProduct Koszul Operator.PairingData OddExtension
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t : ℕ} {P : Parameters R} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (X : StepCoupling G A P)

/-- The value for `e = z` of the first component of the vector field. -/
def bulkEtaAt (z : ℂ) : G.SpaceAt P (h+0+(t+1)+1) :=
  ⟨((bulkLabels G).evaluate z).rTensor R (X.bulkEta hG).val,
    (bulkLabels G).evaluate_mem z (Subtype.prop _)⟩

/-- The value for `e = z` of the second component of the vector field, with the source of the jump
`j`. -/
def wallEtaAt (j z : ℂ) : (theory G.odd A 0).SpaceAt P (h+t+1) :=
  ⟨((wallLabels G A).evaluate z).rTensor R (X.wallEta hd j).val,
    (wallLabels G A).evaluate_mem z (Subtype.prop _)⟩

section Shifted

variable {hG hd X} {Y : StepCoupling G A P.extend} {j : ℂ}

/-- The value for `e = z` of the shifted bulk coupling. -/
theorem shifted_bulkAt (h1 : Y.bulk = G.withStep.shiftCoupling P X.bulk (X.bulkEta hG)) (z : ℂ) :
    Y.bulkAt z = G.shiftCoupling P (X.bulkAt z) (X.bulkEtaAt hG z) := by
  refine Subtype.ext ((Y.evaluate_bulk z).symm.trans ?_)
  rw [h1]
  exact ((bulkLabels G).evaluate_shift P z _ _).trans
    (congrArg (fun x => (base P.parity).toLinearMap.lTensor _ x + _) (X.evaluate_bulk z))

/-- The value for `e = z` of the shifted coupling on the wall. -/
theorem shifted_wallAt (h2 : Y.wall j = (X.wall j).shift (X.wallEta hd j)) (z : ℂ) :
    Y.wallAt z = (X.wallAt z).shift (X.wallEtaAt hd j z) := by
  refine Subtype.ext ((Y.evaluate_wall j z).symm.trans ?_)
  rw [h2]
  exact ((wallLabels G A).evaluate_shift P z _ _).trans
    (congrArg (fun x => (base P.parity).toLinearMap.lTensor _ x + _) (X.evaluate_wall j z))

end Shifted

include hA

section Jump

variable (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (m j : ℂ) {L : ℝ}
  (hL : 0 < L)

include hL

/-- **The anomaly for a wall and the values of the vector field** of the theory with the additional
letters, for the mean value `m` and the jump `j` of `e`. -/
theorem jump_shift :
    effectiveAnomaly (X.bulkAt (m - j/2)) (X.bulkAt (m + j/2)) (X.wallAt m) φ ψ L =
      -(coeff P.parity).lTensor _ (shiftedAction (X.bulkAt (m - j/2)) (X.bulkAt (m + j/2))
        (X.wallAt m) φ ψ (X.bulkEtaAt hG (m - j/2)) (X.bulkEtaAt hG (m + j/2))
          (X.wallEtaAt hd j m) L) := by
  obtain ⟨Y, h1, h2⟩ := X.exists_shifted hG hA hd j
  have a1 := step_variation hG hA hd X m j hL h1 h2 φ ψ le_rfl le_rfl
  rw [Quantity.anomaly.effective_jump hG hA hd φ ψ X m j le_rfl hL,
    Quantity.value.effective_jump hG hA hd φ ψ Y m j le_rfl hL, shifted_bulkAt h1,
    shifted_bulkAt h1, shifted_wallAt h2] at a1
  exact a1

end Jump

/-- **The values for `e = z` of the vector field without a source** are the components of the vector
field of statement D12 at the values of the couplings. -/
theorem constant_values (z : ℂ) :
    X.bulkEtaAt hG z = Intrinsic.bulkEta hG (dim_pos one_pos) (X.bulkAt z) ∧
      X.wallEtaAt hd 0 z = FiniteCoupling.eta hd one_pos (X.bulkAt z) (X.wallAt z) := by
  refine (shift_unique hd (X.bulkAt z) (X.bulkAt z) (X.wallAt z) (z₀ := X.bulkEtaAt hG z)
    (z₀' := Intrinsic.bulkEta hG (dim_pos one_pos) (X.bulkAt z)) fun φ ψ L hL => ?_).2
  have a1 := X.jump_shift hG hA hd φ ψ z 0 hL
  rw [zero_div, sub_zero, add_zero, anomaly_same hG hA hd φ ψ _ _ hL] at a1
  refine neg_injective (a1.symm.trans ?_)
  rw [shiftedAction, action_same hG hA hd φ ψ _ _ hL]
  exact Quantity.coupling_variation φ ψ hG hA hd one_pos (X.bulkAt z) (X.wallAt z) hL

include hd in
/-- **The value for `e = z` of the vector field in the bulk** is the vector field at the value of
the coupling. -/
theorem bulkEtaAt_eq (z : ℂ) :
    X.bulkEtaAt hG z = Intrinsic.bulkEta hG (dim_pos one_pos) (X.bulkAt z) :=
  (X.constant_values hG hA hd z).1

include hG in
/-- **The anomaly for a wall as a variation.** It is minus the coefficient of `θ` in the action, if
the couplings in the bulk are shifted by `θ` times their vector fields, and the coupling on the wall
by `θ` times the value for `e = m` of the vector field of the theory with the additional letters. -/
theorem jump_variation (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J)
    (m j : ℂ) {L : ℝ} (hL : 0 < L) :
    effectiveAnomaly (X.bulkAt (m - j/2)) (X.bulkAt (m + j/2)) (X.wallAt m) φ ψ L =
      -(coeff P.parity).lTensor _ (shiftedAction (X.bulkAt (m - j/2)) (X.bulkAt (m + j/2))
        (X.wallAt m) φ ψ (Intrinsic.bulkEta hG (dim_pos one_pos) (X.bulkAt (m - j/2)))
        (Intrinsic.bulkEta hG (dim_pos one_pos) (X.bulkAt (m + j/2))) (X.wallEtaAt hd j m) L) := by
  rw [X.jump_shift hG hA hd φ ψ m j hL, X.bulkEtaAt_eq hG hA hd, X.bulkEtaAt_eq hG hA hd]

end HTProof.Pairing.Defect.Intrinsic.Wall.StepCoupling
end
