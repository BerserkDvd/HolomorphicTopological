module

public import HTProof.Fields.Wall.VectorField

/-!
# Change of the parameters for a wall

Layer F, for statement D13 of `SPEC.md`. A morphism of parameter algebras maps the action, the
anomaly and the vector field for a wall to those of the images of the couplings
(`effectiveAction_natural`, `effectiveAnomaly_natural`, `eta_natural`). This follows from the same
statements for D12, applied to the theory with the additional letters. In particular the action has
no term with a new odd parameter `θ`, if the couplings are not shifted (`coeff_shiftedAction_zero`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul Operator.PairingData OddExtension
open Quantum (Change transport)
open scoped Classical

variable {ι κ σ J R V : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  [Ring V] [Algebra ℂ V] {h t : ℕ} {P : Parameters R} {Q : Parameters V}
  {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (f : Change P Q)
  (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J)
  (g₀ g₁ : G.SpaceAt P (h+0+(t+1))) (δ : FiniteCoupling G A P) {L : ℝ} (hL : 0 < L)

/-- The values of the image of the couplings with letters `e`. -/
theorem map_stepCoupling : ((stepCoupling g₀ g₁ δ).map f).bulkAt 0 = transport G f g₀ ∧
    ((stepCoupling g₀ g₁ δ).map f).bulkAt 1 = transport G f g₁ ∧
      ((stepCoupling g₀ g₁ δ).map f).wallAt (1/2) = δ.transport f := by
  rw [StepCoupling.map_bulkAt, StepCoupling.map_bulkAt, StepCoupling.map_wallAt,
    stepCoupling_below, stepCoupling_above, stepCoupling_wall]
  exact ⟨rfl, rfl, rfl⟩

include hG hA hd

section

include hL

/-- The action and the anomaly for a wall commute with morphisms of the parameters. -/
theorem _root_.HTProof.Quantity.effective_natural (q : Quantity) :
    f.alg.toLinearMap.lTensor _ (q.effective g₀ g₁ δ φ ψ L) =
      q.effective (P := Q) (transport G f g₀) (transport G f g₁) (δ.transport f) φ ψ L := by
  let X := stepCoupling g₀ g₁ δ
  obtain ⟨e0, e1, e2⟩ := map_stepCoupling f g₀ g₁ δ
  have h1 := q.effective_step hG hA hd φ ψ X le_rfl hL
  have h2 := q.effective_step hG hA hd φ ψ (X.map f) le_rfl hL
  rw [stepCoupling_below, stepCoupling_above, stepCoupling_wall] at h1
  rw [e0, e1, e2] at h2
  rw [← h1, ← h2]
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun p => ?_)
  rw [map_sub, sub_eq_zero]
  refine tendsto_nhds_unique (q.limit φ ψ hL (1/2) 1 hG hA hd X
    (p ∘ₗ f.alg.toLinearMap.lTensor _) le_rfl) ?_
  refine (q.limit φ ψ hL (1/2) 1 hG hA hd (X.map f) p le_rfl).congr fun k => ?_
  have h3 (φ ψ) := q.coupling_natural (σ := σ) (J := Option J) φ ψ
    (PairingData.withStep_compatible hG) hA hd one_pos f X.bulk (X.wall 1) hL
  rw [X.map_bulk, X.map_wall, Quantity.difference, ← h3, ← h3, ← map_sub]
  rfl

/-- **The effective action for a wall commutes with morphisms of the parameters.** -/
theorem effectiveAction_natural : f.alg.toLinearMap.lTensor _ (effectiveAction g₀ g₁ δ φ ψ L) =
    effectiveAction (P := Q) (transport G f g₀) (transport G f g₁) (δ.transport f) φ ψ L :=
  Quantity.value.effective_natural hG hA hd f φ ψ g₀ g₁ δ hL

/-- The anomaly for a wall commutes with morphisms of the parameters. -/
theorem effectiveAnomaly_natural : f.alg.toLinearMap.lTensor _ (effectiveAnomaly g₀ g₁ δ φ ψ L) =
    effectiveAnomaly (P := Q) (transport G f g₀) (transport G f g₁) (δ.transport f) φ ψ L :=
  Quantity.anomaly.effective_natural hG hA hd f φ ψ g₀ g₁ δ hL

/-- Without a shift the action has no term with `θ`. -/
theorem coeff_shiftedAction_zero :
    (coeff P.parity).lTensor _ (shiftedAction g₀ g₁ δ φ ψ 0 0 0 L) = 0 := by
  rw [shiftedAction, WaveSum.shiftCoupling_zero, WaveSum.shiftCoupling_zero, δ.shift_zero,
    ← effectiveAction_natural hG hA hd (Quantum.inclusion P) φ ψ g₀ g₁ δ hL]
  exact coeff_base_tensor _

end

/-- **The vector field on the coupling of the wall commutes with morphisms of the parameters.** -/
theorem eta_natural : f.alg.toLinearMap.lTensor _ (eta hd g₀ g₁ δ).val =
    (eta (P := Q) hd (transport G f g₀) (transport G f g₁) (δ.transport f)).val := by
  let X := stepCoupling g₀ g₁ δ
  obtain ⟨e0, e1, e2⟩ := map_stepCoupling f g₀ g₁ δ
  have h1 := eta_of_step hG hA hd (X.map f)
  rw [e0, e1, e2] at h1
  have h2 : f.alg.toLinearMap.lTensor _ (X.wallEta hd 1).val = ((X.map f).wallEta hd 1).val := by
    rw [StepCoupling.wallEta, StepCoupling.wallEta, X.map_bulk, X.map_wall]
    exact FiniteCoupling.eta_natural hA hd one_pos f _ _
  rw [← h1]
  change f.alg.toLinearMap.lTensor _ (((wallLabels G A).evaluate (1/2)).rTensor R _) =
    ((wallLabels G A).evaluate (1/2)).rTensor V ((X.map f).wallEta hd 1).val
  rw [← h2, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

end HTProof.Pairing.Defect.Intrinsic.Wall
end
