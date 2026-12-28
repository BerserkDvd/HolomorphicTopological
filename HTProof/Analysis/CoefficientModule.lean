module

public import HTProof.Analysis.TensorCoefficients

/-!
# Elements with coefficients in an algebra, as a module over this algebra

Layer A. Let `M` be a complex vector space and `R` an algebra, which
need not be commutative. The elements of `M ⊗ R` are a left module over `R`: the elements of `R`
multiply the coefficients (`coeffMul`). This module structure is an instance in the namespace
`CoefficientModule`.

* `coefficientLinear`: a complex linear map which commutes with the multiplication of the
  coefficients is linear over `R`. For a map on `M` see `onCoefficients`.
* `coefficientsIn_le_smul`: elements with coefficients in a left ideal `I` are in `I (M ⊗ R)`.
* `monomialBasis`: the monomials are a basis of the polynomials with coefficients in `R`.
-/

@[expose] public section
noncomputable section

namespace HTProof

open TensorProduct
open scoped Classical

section Module

variable (M R : Type*) [AddCommGroup M] [Module ℂ M] [Ring R] [Algebra ℂ R]

/-- The multiplication of the coefficients as a homomorphism of rings. -/
def coeffHom : R →+* Module.End ℂ (M ⊗[ℂ] R) where
  toFun := coeffMul M
  map_one' := LinearMap.ext coeffMul_one
  map_mul' r s := LinearMap.ext (coeffMul_mul r s)
  map_zero' := map_zero _
  map_add' := map_add _

namespace CoefficientModule

/-- **The module structure on `M ⊗ R`.** The elements of `R` multiply the coefficients from the
left. -/
scoped instance : Module R (M ⊗[ℂ] R) := Module.compHom _ (coeffHom M R)

/-- The complex numbers act through the algebra. -/
scoped instance : IsScalarTower ℂ R (M ⊗[ℂ] R) :=
  ⟨fun c r X => LinearMap.congr_fun (map_smul (coeffMul M) c r) X⟩

end CoefficientModule

end Module

open CoefficientModule

variable {M N R : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [Ring R]
  [Algebra ℂ R]

/-- The scalar multiplication is the multiplication of the coefficients. -/
theorem smul_eq_coeffMul (r : R) (X : M ⊗[ℂ] R) : r • X = coeffMul M r X := rfl

/-- An element with one coefficient. -/
theorem tmul_eq_smul (m : M) (r : R) : m ⊗ₜ[ℂ] r = r • m ⊗ₜ[ℂ] (1 : R) :=
  ((coeffMul_tmul r m 1).trans (by rw [mul_one])).symm

/-- A linear map which commutes with the multiplication of the coefficients is linear over `R`. -/
def coefficientLinear (f : M ⊗[ℂ] R →ₗ[ℂ] N ⊗[ℂ] R)
    (hf : ∀ r X, f (coeffMul M r X) = coeffMul N r (f X)) : M ⊗[ℂ] R →ₗ[R] N ⊗[ℂ] R where
  toFun := f
  map_add' := map_add f
  map_smul' := hf

/-- A linear map on `M`, with the same values on the coefficients. -/
def onCoefficients (f : M →ₗ[ℂ] N) : M ⊗[ℂ] R →ₗ[R] N ⊗[ℂ] R :=
  coefficientLinear (f.rTensor R) (coeffMul_map f)

/-- The values on elements with one coefficient. -/
theorem onCoefficients_tmul (f : M →ₗ[ℂ] N) (m : M) (r : R) :
    onCoefficients f (m ⊗ₜ[ℂ] r) = f m ⊗ₜ[ℂ] r := rfl

/-- A linear map on `M` commutes with linear maps on the coefficients. -/
theorem lTensor_onCoefficients {V : Type*} [Ring V] [Algebra ℂ V] (g : R →ₗ[ℂ] V) (f : M →ₗ[ℂ] N)
    (X : M ⊗[ℂ] R) : g.lTensor N (onCoefficients f X) = onCoefficients f (g.lTensor M X) := by
  refine LinearMap.congr_fun (?_ : g.lTensor N ∘ₗ f.rTensor R = f.rTensor V ∘ₗ g.lTensor M) X
  rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-- **Coefficients in an ideal.** The elements of `M ⊗ R` with coefficients in a left ideal `I` are
in `I (M ⊗ R)`. -/
theorem coefficientsIn_le_smul (I : Ideal R) : coefficientsIn M (I.restrictScalars ℂ) ≤
    (I • (⊤ : Submodule R (M ⊗[ℂ] R))).restrictScalars ℂ :=
  coefficientsIn_le fun m r hr => by
    rw [tmul_eq_smul]
    exact Submodule.smul_mem_smul hr trivial

/-! ### Polynomials -/

section Polynomials

variable {σ : Type*}

/-- The coefficients of the monomials in an element `O ⊗ v`. -/
theorem monomialCoefficients_tmul {V : Type*} [AddCommGroup V] [Module ℂ V] (O : MvPolynomial σ ℂ)
    (v : V) (d : σ →₀ ℕ) : monomialCoefficients (O ⊗ₜ[ℂ] v) d = O.coeff d • v :=
  TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply (MvPolynomial.basisMonomials σ ℂ) O v d

/-- The coefficients of the monomials in a multiple. -/
theorem monomialCoefficients_smul (r : R) (O : MvPolynomial σ ℂ ⊗[ℂ] R) (d : σ →₀ ℕ) :
    monomialCoefficients (r • O) d = r * monomialCoefficients O d := by
  induction O using TensorProduct.inductionOn with
  | tmul O s =>
    rw [smul_eq_coeffMul, coeffMul_tmul, monomialCoefficients_tmul, monomialCoefficients_tmul,
      mul_smul_comm]
  | add O Q hO hQ => rw [smul_add, map_add, map_add, Finsupp.add_apply, hO, hQ, Finsupp.add_apply,
      mul_add]

variable (R σ) in
/-- **The monomials are a basis** of the polynomials with coefficients in `R`. -/
def monomialBasis : Module.Basis (σ →₀ ℕ) R (MvPolynomial σ ℂ ⊗[ℂ] R) :=
  .ofRepr { monomialCoefficients with
    map_smul' := fun r O => Finsupp.ext (monomialCoefficients_smul r O) }

/-- The vectors of the basis. -/
theorem monomialBasis_apply (d : σ →₀ ℕ) :
    monomialBasis R σ d = MvPolynomial.monomial d 1 ⊗ₜ[ℂ] 1 := by
  refine (monomialBasis R σ).repr.injective (Finsupp.ext fun d' => ?_)
  refine Eq.trans ?_ (monomialCoefficients_tmul _ (1 : R) d').symm
  rw [Module.Basis.repr_self, MvPolynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

/-- The vector of the basis for the constant monomial is the polynomial `1`. -/
theorem monomialBasis_zero : monomialBasis R σ 0 = 1 ⊗ₜ[ℂ] 1 := monomialBasis_apply 0

/-- The multiplication of a monomial by a variable. -/
theorem mulLeft_monomialBasis (s : σ) (d : σ →₀ ℕ) :
    onCoefficients (LinearMap.mulLeft ℂ (MvPolynomial.X s)) (monomialBasis R σ d) =
      monomialBasis R σ (d + .single s 1) := by
  rw [monomialBasis_apply, monomialBasis_apply, onCoefficients_tmul, LinearMap.mulLeft_apply,
    add_comm, MvPolynomial.monomial_single_add, pow_one]

end Polynomials

end HTProof
end
