module

public import HTProof.Fields.EvenOperators
public import HTProof.Fields.EvenParameter

/-!
# Two new odd parameters

Layer F, for statement D5 of `SPEC.md`. We add two new odd parameters `θ₁` and `θ₂` to
an algebra of parameters `R` (`Parameters.dualInclusion`). The parameter `θ₁ θ₂` is even, it is
small (`Parameters.dual_mem`), and its square is zero. It can be cancelled as a factor of the
elements of `R` (`Parameters.dual_free`) and of elements with coefficients in `R`
(`Parameters.dual_cancel`). It is the parameter `s` of statement D5.

Linear maps which are defined for all parameters and for two chosen small even parameters
(`ParameterMaps`) can commute with changes of the parameters (`IsNatural`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open TensorProduct
open Quantum (Change)
open scoped Classical

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-! ### Two new odd parameters -/

namespace Parameters

open OddExtension

variable {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)

/-- **The inclusion of the parameters** in the parameters with two new odd elements `θ₁`, `θ₂`. -/
def dualInclusion : Change P P.extend.extend where
  alg := (base P.extend.parity).comp (base P.parity)
  ideal _ hr := (Quantum.inclusion P.extend).ideal _ ((Quantum.inclusion P).ideal _ hr)
  graded r := (parity_base _ _).trans (congrArg _ (parity_base _ r))
  hbar := rfl

/-- The parameter `θ₁ θ₂` is small. -/
theorem dual_mem : P.dual ∈ P.extend.extend.ideal := by
  change body P.extend.parity (mark P.extend.parity _) ∈ P.extend.ideal
  rw [body_mark]
  exact zero_mem _

/-- **The even parameter `θ₁ θ₂` is free over the given parameters**: `θ₁ θ₂ r = 0` implies
`r = 0`. -/
theorem dual_free {r : R} (h : P.dual * P.dualInclusion.alg r = 0) : r = 0 := by
  have h1 := congrArg (fun a => coeff P.parity (coeff P.extend.parity a))
    ((P.dual_base r).symm.trans h)
  simpa only [coeff_mark, map_zero] using h1

/-- The parameter `θ₁ θ₂` can be cancelled as a factor of elements with coefficients in the given
parameters. -/
theorem dual_cancel {X : M ⊗[ℂ] R}
    (h : coeffMul _ P.dual (P.dualInclusion.alg.toLinearMap.lTensor M X) = 0) : X = 0 := by
  let g : R →ₗ[ℂ] Ext P.extend.parity :=
    (LinearMap.mulLeft ℂ P.dual).comp P.dualInclusion.alg.toLinearMap
  have h1 (r : R) (hr : g r = 0) : r = 0 := P.dual_free hr
  refine lTensor_eq_zero (W := Ext P.extend.parity) g h1 ?_
  rw [LinearMap.lTensor_comp]
  exact h

/-- A small even parameter. -/
def IsSmallEven (x : R) : Prop := x ∈ P.ideal ∧ P.parity x = x

/-- The multiples of a small even parameter by complex numbers. -/
theorem IsSmallEven.smul {P : Parameters R} {x : R} (hx : P.IsSmallEven x) (z : ℂ) :
    P.IsSmallEven (z • x) :=
  ⟨Submodule.smul_of_tower_mem _ z hx.1, by rw [map_smul, hx.2]⟩

/-- The image of a small even parameter under a change of the parameters. -/
theorem IsSmallEven.change {V : Type} [Ring V] [Algebra ℂ V] {P : Parameters R} {Q : Parameters V}
    {x : R} (hx : P.IsSmallEven x) (f : Change P Q) : Q.IsSmallEven (f.alg x) :=
  ⟨f.ideal x hx.1, f.even hx.2⟩

end Parameters

/-! ### Maps which are defined for all parameters -/

variable (M N) in
/-- Linear maps from elements of `M` to elements of `N` with coefficients in the parameters, for all
parameters and for two chosen parameters `x` and `k`. -/
abbrev ParameterMaps : Type 1 := ∀ {R : Type} [Ring R] [Algebra ℂ R], Parameters R → R → R →
  (M ⊗[ℂ] R →ₗ[ℂ] N ⊗[ℂ] R)

/-- The maps commute with changes of the parameters, if `x` and `k` are small and even. -/
structure IsNatural (D : ParameterMaps M N) : Prop where
  change : ∀ {R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] {P : Parameters R}
    {Q : Parameters V} (f : Change P Q) {x k : R}, P.IsSmallEven x → P.IsSmallEven k →
      ∀ X : M ⊗[ℂ] R, D Q (f.alg x) (f.alg k) (f.alg.toLinearMap.lTensor M X) =
        f.alg.toLinearMap.lTensor N (D P x k X)

end HTProof.Pairing
end
