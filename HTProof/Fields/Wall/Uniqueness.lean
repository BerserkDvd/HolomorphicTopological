module

public import HTProof.Fields.Wall.Coupling
public import HTProof.Fields.Wall.Separation

/-!
# The variation of the action for a wall determines the direction

Layer D, for statement D13 of `SPEC.md`. At small scales the action for a wall tends to the sum of
the integrals of the two bulk couplings over the two half spaces and of the coupling on the wall
over the wall (`couplingIntegral`, `effectiveAction_small`). So the coefficient of an odd parameter
`θ` in the action for the couplings shifted by `θ z₀`, `θ z₁` and `θ w` determines `z₀`, `z₁` and
`w`, if it is known for all test fields and all scales (`shift_unique`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul Operator.PairingData JetWord OddExtension Filter Topology
open scoped Classical

/-- The coefficient of `θ` in the integral of a coupling shifted by `θ z`. -/
theorem coeff_integral_shift {R M ν : Type} [Ring R] [Algebra ℂ R] [AddCommGroup M] [Module ℂ M]
    {P : Parameters R} {H T d : ℕ} (F : PairingData ν H T) (I : In F.odd H →ₗ[ℂ] M)
    (x : In F.odd H ⊗[ℂ] R) (z : F.SpaceAt P d) :
    (coeff P.parity).lTensor M (I.rTensor _
      ((base P.parity).toLinearMap.lTensor _ x + F.moveTheta P z.val)) =
        (-1 : ℂ)^d • I.rTensor R z.val := by
  rw [coeff_rTensor, map_add, coeff_base_tensor, zero_add, F.moveTheta_val, map_smul,
    coeff_mark_tensor, map_smul]

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t : ℕ} {P : Parameters R} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
  (g₀ g₁ : G.SpaceAt P (h+0+(t+1))) (δ : FiniteCoupling G A P)

section Small

variable (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J)

/-- **The integral of the couplings for a wall**: the integral of `g₀` over the half space below the
wall, plus the integral of `g₁` over the half space above the wall, plus the integral of `δ` over
the wall. -/
def couplingIntegral : Response σ R :=
  (G.sideIntegral φ false).rTensor R g₀.val + (G.sideIntegral φ true).rTensor R g₁.val +
    (integral G.odd A φ ψ).rTensor R δ.val

include hd in
/-- **At small scales the action tends to the integral of the couplings.** -/
theorem effectiveAction_small {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℂ W] (p : Response σ R →ₗ[ℂ] W) :
    Tendsto (fun L => p (effectiveAction g₀ g₁ δ φ ψ L)) (𝓝[>] 0)
      (𝓝 (p (couplingIntegral g₀ g₁ δ φ ψ))) := by
  have h1 := action_small φ ψ P.hbar (chosenFamily g₀) (chosenFamily g₁) δ.prop.choose hd p
    (Finite.vertexBound P ((chosenFamily g₀).add (chosenFamily g₁)))
  rwa [chosenFamily_value, chosenFamily_value, δ.prop.choose_spec.value_eq] at h1

end Small

/-- The action for the couplings shifted by a new odd parameter `θ` times `z₀`, `z₁` and `w`. -/
def shiftedAction (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J)
    (z₀ z₁ : G.SpaceAt P (h+0+(t+1)+1)) (w : (theory G.odd A 0).SpaceAt P (h+t+1)) (L : ℝ) :
    Response σ (Ext P.parity) :=
  effectiveAction (P := P.extend) (G.shiftCoupling P g₀ z₀) (G.shiftCoupling P g₁ z₁) (δ.shift w)
    φ ψ L

include hd in
/-- The coefficient of `θ` at small scales. -/
theorem coeff_shiftedAction_small (φ : TestField G.odd (h+0) (t+1) σ J)
    (ψ : TestField A.odd h t σ J) (z₀ z₁ : G.SpaceAt P (h+0+(t+1)+1))
    (w : (theory G.odd A 0).SpaceAt P (h+t+1)) {W : Type} [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    (p : Response σ R →ₗ[ℂ] W) :
    Tendsto (fun L => p ((coeff P.parity).lTensor _ (shiftedAction g₀ g₁ δ φ ψ z₀ z₁ w L)))
      (𝓝[>] 0) (𝓝 (p ((-1 : ℂ)^(h+0+(t+1)+1) • ((G.sideIntegral φ false).rTensor R z₀.val +
        (G.sideIntegral φ true).rTensor R z₁.val) +
          (-1 : ℂ)^(h+t+1) • (integral G.odd A φ ψ).rTensor R w.val))) := by
  have h1 := effectiveAction_small (P := P.extend) hd (G.shiftCoupling P g₀ z₀)
    (G.shiftCoupling P g₁ z₁) (δ.shift w) φ ψ (p ∘ₗ (coeff P.parity).lTensor _)
  refine h1.trans_eq (congrArg 𝓝 (congrArg p ?_))
  change (coeff P.parity).lTensor _ (_ + _ + _) = _
  rw [map_add, map_add, smul_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (coeff_integral_shift G _ g₀.val z₀)
    (coeff_integral_shift G _ g₁.val z₁)) (coeff_integral_shift (theory G.odd A 0) _ δ.val w)

include hd in
/-- **The coefficient of `θ` in the shifted action determines the shift.** -/
theorem shift_unique {z₀ z₀' z₁ z₁' : G.SpaceAt P (h+0+(t+1)+1)}
    {w w' : (theory G.odd A 0).SpaceAt P (h+t+1)}
    (H : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (L : ℝ), 0 < L →
      (coeff P.parity).lTensor _ (shiftedAction g₀ g₁ δ φ ψ z₀ z₁ w L) =
        (coeff P.parity).lTensor _ (shiftedAction g₀ g₁ δ φ ψ z₀' z₁' w' L)) :
    z₀ = z₀' ∧ z₁ = z₁' ∧ w = w' := by
  have hs (k : ℕ) : (-1 : ℂ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  obtain ⟨e0, e1, e2⟩ := separate G A (hs (h+0+(t+1)+1)) (hs (h+t+1)) (u₀ := z₀.val - z₀'.val)
    (u₁ := z₁.val - z₁'.val) (v := w.val - w'.val) fun {σ J} _ _ _ φ ψ => by
      refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun p => ?_
      have h1 := coeff_shiftedAction_small hd g₀ g₁ δ φ ψ z₀ z₁ w p
      have h2 := coeff_shiftedAction_small hd g₀ g₁ δ φ ψ z₀' z₁' w' p
      have h3 := tendsto_nhds_unique (h1.congr' (by
        filter_upwards [self_mem_nhdsWithin] with L hL
        rw [H φ ψ L hL])) h2
      rw [← sub_eq_zero, ← map_sub] at h3
      rw [← h3]
      refine congrArg p ?_
      simp only [map_sub, smul_add, smul_sub]
      abel
  exact ⟨Subtype.ext (sub_eq_zero.mp e0), Subtype.ext (sub_eq_zero.mp e1),
    Subtype.ext (sub_eq_zero.mp e2)⟩

end HTProof.Pairing.Defect.Intrinsic.Wall
end
