module

public import HTProof.Fields.IntrinsicFields

/-!
# The integrals determine an interaction of the bulk and one on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. This is statement F3 for a defect with fields of
its own. Let the codimension `r+s` of the defect be positive. Let `x` be an interaction of the bulk
and `y` an interaction on the defect. If the integral of `x` over the bulk plus the integral of `y`
over the defect is zero for all test fields, then `x = 0` and `y = 0` (`sum_eq_zero_iff`). So the
functional `I_g + ∫_Y δ` of a pair of couplings (`combined`) determines `g` and `δ`
(`combined_eq_iff`).

The proof first shows `x = 0` (`separate`). It uses pairs of test fields of the bulk which have the
same restriction to the defect and differ in a component of top degree (`withoutVolume`). The
difference of the values on the two is a value of `x` alone.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct
open scoped Classical
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k : ℕ}
open Probe

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

/-- If the integral of `x` over the bulk plus the integral of `y` over the defect is zero for all
test fields, then `x = 0`. -/
theorem separate (hc : 0 < r+s) (x : In G.odd (h+r)) (y : Local G.odd A r)
    (he : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J),
      G.integratedClass φ x + integral G.odd A φ ψ y = 0) : x = 0 := by
  refine G.eq_zero_of_samples x fun i p _ => ?_
  let ψ : TestField A.odd h t (Tags (i.1+1)) (Fin (i.1+1)) := .zero A.odd
  have h₀ := he (withoutVolume G i.2 p) ψ
  have h₁ := he (field G.odd i.2 (t+s) p) ψ
  have ht : test G.odd A (withoutVolume G i.2 p) ψ =
      test G.odd A (field G.odd i.2 (t+s) p) ψ := by
    unfold test
    apply (TestField.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _).mpr
    rw [restrict_withoutVolume G hc]
    exact ⟨rfl,rfl,rfl⟩
  rw [integral,ht] at h₀
  rw [integral] at h₁
  have h₂ := add_right_cancel (h₁.trans h₀.symm)
  unfold sample
  dsimp only
  rw [LinearMap.smul_apply,LinearMap.comp_apply,h₂,removed,smul_zero]

/-- **Test fields detect the interactions of the bulk and on the defect independently.** The
interactions `x` and `y` have coefficients in a vector space `V`. -/
theorem sum_eq_zero_iff (hc : 0 < r+s) {V : Type} [AddCommGroup V] [Module ℂ V]
    (x : In G.odd (h+r) ⊗[ℂ] V) (y : Local G.odd A r ⊗[ℂ] V) :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J),
      (G.integratedClass φ).rTensor V x + (integral G.odd A φ ψ).rTensor V y = 0) ↔
      x = 0 ∧ y = 0 := by
  constructor
  · intro he
    have hx : x = 0 := by
      refine parameterCoeff_ext fun p =>
        separate G A hc (parameterCoeff p x) (parameterCoeff p y) ?_
      intro σ J _ _ _ φ ψ
      rw [parameterCoeff_map,parameterCoeff_map,← map_add,he φ ψ,map_zero]
    refine ⟨hx,parameterCoeff_ext fun p => faithful G.odd A s _ ?_⟩
    intro σ J _ _ _ φ ψ
    have hy := he φ ψ
    rw [hx,map_zero,zero_add] at hy
    rw [parameterCoeff_map,hy,map_zero]
  · rintro ⟨rfl,rfl⟩ σ J _ _ _ φ ψ
    rw [map_zero,map_zero,zero_add]

variable {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)

/-- The functional `I_g + ∫_Y δ` of the coupling `g` of the bulk and the coupling `δ` on the defect,
for the test fields `φ` of the bulk and `ψ` of the defect. -/
def combined (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd A P r)
    [Fintype σ] [Fintype J] (φ : TestField G.odd (h+r) (t+s) σ J)
    (ψ : TestField A.odd h t σ J) : Grassmann σ ⊗[ℂ] R :=
  (G.integratedClass φ).rTensor R g.val + (integral G.odd A φ ψ).rTensor R δ.val

/-- **The two couplings are determined by the functional** `I_g + ∫_Y δ` on all test fields. -/
theorem combined_eq_iff (hc : 0 < r+s) (g g' : G.SpaceAt P (h+r+(t+s)))
    (δ δ' : Coupling G.odd A P r) :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J),
      combined G A P g δ φ ψ = combined G A P g' δ' φ ψ) ↔ g = g' ∧ δ = δ' := by
  constructor
  · intro he
    suffices hz : g.val - g'.val = 0 ∧ δ.val - δ'.val = 0 from
      ⟨Subtype.ext (sub_eq_zero.mp hz.1),Subtype.ext (sub_eq_zero.mp hz.2)⟩
    apply (sum_eq_zero_iff G A hc _ _).mp
    intro σ J _ _ _ φ ψ
    erw [map_sub,map_sub,sub_add_sub_comm]
    exact sub_eq_zero.mpr (he φ ψ)
  · rintro ⟨rfl,rfl⟩ σ J _ _ _ φ ψ
    rfl

end HTProof.Pairing.Defect.Intrinsic
end
