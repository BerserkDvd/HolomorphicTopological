module

public import HTProof.Uniform.Coefficients

/-!
# Coefficients which are polynomials times one parameter

Layer F, for section 8 of `SPEC.md`. The coefficients of uniform couplings are elements of `Coeff A R`, polynomials in
`ħ²` and the `ν_a` with coefficients in the parameters `R`. Often they are polynomials with complex coefficients, times
one parameter `x ∈ R` for the whole coupling (`withParameter x`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open TensorProduct

variable {A M R : Type} [AddCommGroup M] [Module ℂ M] [Ring R] [Algebra ℂ R]

/-- An element with coefficients in the polynomials in `ħ²` and the `ν_a`, times a parameter `x`. -/
def withParameter (x : R) : M ⊗[ℂ] MvPolynomial (Option A) ℂ →ₗ[ℂ] M ⊗[ℂ] Coeff A R :=
  LinearMap.lTensor M ((TensorProduct.mk ℂ (MvPolynomial (Option A) ℂ) R).flip x)

theorem withParameter_tmul (x : R) (m : M) (f : MvPolynomial (Option A) ℂ) :
    withParameter x (m ⊗ₜ[ℂ] f) = m ⊗ₜ[ℂ] (f ⊗ₜ[ℂ] x) := rfl

end HTProof.Uniform
end
