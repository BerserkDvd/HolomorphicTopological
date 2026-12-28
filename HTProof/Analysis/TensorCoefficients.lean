module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The coefficients of the elements of a tensor product

Layer A. The elements of `M ⊗ V`, for complex vector spaces `M` and `V`, are considered as elements
of `M` with coefficients in `V`.

* `coefficientsIn M S`: the elements with coefficients in a subspace `S` of `V`.
* `lTensor_eq_zero`: a linear map on `V` which is injective is injective on `M ⊗ V`.
* `coeffMul`: the multiplication of the coefficients by an element of an algebra `R` from the left,
  for `V = R`. It commutes with linear maps on `M` (`coeffMul_map`) and with homomorphisms of
  algebras (`coeffMul_lTensor`).
* `monomialCoefficients`: the coefficients of the monomials in a polynomial with coefficients
  in `V`.
-/

@[expose] public section
noncomputable section

namespace HTProof

open TensorProduct
open scoped Classical

variable {M N V W : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

section Subspace

variable {S : Submodule ℂ V}

variable (M S) in
/-- **The elements of `M ⊗ V` with coefficients in the subspace `S`** of `V`. -/
def coefficientsIn : Submodule ℂ (M ⊗[ℂ] V) := LinearMap.range (S.subtype.lTensor M)

/-- A subspace which contains the elements `m ⊗ v` with `v` in `S` contains all elements with
coefficients in `S`. -/
theorem coefficientsIn_le {U : Submodule ℂ (M ⊗[ℂ] V)} (h : ∀ m, ∀ v ∈ S, m ⊗ₜ[ℂ] v ∈ U) :
    coefficientsIn M S ≤ U := by
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul m v => exact h m v.val v.prop
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- An injective linear map on the coefficients is injective on `M ⊗ V`. -/
theorem lTensor_eq_zero (f : V →ₗ[ℂ] W) (hf : ∀ v, f v = 0 → v = 0) {x : M ⊗[ℂ] V}
    (h : f.lTensor M x = 0) : x = 0 :=
  (injective_iff_map_eq_zero _).mp (Module.Flat.lTensor_preserves_injective_linearMap (M := M) f
    ((injective_iff_map_eq_zero f).mpr hf)) x h

end Subspace

/-! ### Coefficients in an algebra -/

section Multiply

variable {R R' A : Type*} [Ring R] [Algebra ℂ R] [Ring R'] [Algebra ℂ R']

variable (M) in
/-- The multiplication of the coefficients by an element of the algebra from the left. -/
def coeffMul : R →ₗ[ℂ] M ⊗[ℂ] R →ₗ[ℂ] M ⊗[ℂ] R :=
  (LinearMap.lTensorHom M).comp (LinearMap.mul ℂ R)

/-- The multiplication of the coefficients on the elements `x ⊗ s`. -/
theorem coeffMul_tmul (r : R) (x : M) (s : R) :
    coeffMul M r (x ⊗ₜ[ℂ] s) = x ⊗ₜ[ℂ] (r * s) := rfl

/-- Linear maps commute with the multiplication of the coefficients. -/
theorem coeffMul_map (f : M →ₗ[ℂ] N) (r : R) (x : M ⊗[ℂ] R) :
    f.rTensor R (coeffMul M r x) = coeffMul N r (f.rTensor R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x s => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The tensor product of a linear map and of the multiplication by an element of the algebra. -/
theorem map_mulLeft (f : M →ₗ[ℂ] N) (r : R) (x : M ⊗[ℂ] R) :
    TensorProduct.map f (LinearMap.mulLeft ℂ r) x = coeffMul N r (f.rTensor R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x s => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The multiplication by one does not change the coefficients. -/
theorem coeffMul_one (x : M ⊗[ℂ] R) : coeffMul M (1 : R) x = x := by
  rw [coeffMul, LinearMap.comp_apply]
  exact DFunLike.congr_fun ((congrArg (LinearMap.lTensor M) (LinearMap.mulLeft_one ℂ R)).trans
    (LinearMap.lTensor_id M R)) x

/-- The multiplication of the coefficients by a complex number. -/
theorem coeffMul_scalar (z : ℂ) (x : M ⊗[ℂ] R) : coeffMul M (algebraMap ℂ R z) x = z • x := by
  induction x using TensorProduct.inductionOn with
  | tmul x r => rw [coeffMul_tmul, ← Algebra.smul_def, tmul_smul]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

/-- The multiplication by a product. -/
theorem coeffMul_mul (r s : R) (x : M ⊗[ℂ] R) :
    coeffMul M (r * s) x = coeffMul M r (coeffMul M s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x t => rw [coeffMul_tmul, coeffMul_tmul, coeffMul_tmul, mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The multiplications by two commuting elements commute. -/
theorem coeffMul_comm {r s : R} (h : Commute r s) (x : M ⊗[ℂ] R) :
    coeffMul M r (coeffMul M s x) = coeffMul M s (coeffMul M r x) := by
  rw [← coeffMul_mul, ← coeffMul_mul, h.eq]

/-- A homomorphism of algebras, applied to the coefficients. -/
theorem coeffMul_lTensor (g : R →ₐ[ℂ] R') (r : R) (x : M ⊗[ℂ] R) :
    g.toLinearMap.lTensor M (coeffMul M r x) = coeffMul M (g r) (g.toLinearMap.lTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x s => exact congrArg (x ⊗ₜ[ℂ] ·) (map_mul g r s)
  | add x y hx hy => simp only [map_add, hx, hy]

end Multiply

/-! ### Polynomials -/

section Polynomials

variable {σ : Type*}

/-- **The coefficients of the monomials** in a polynomial with coefficients in `V`. -/
def monomialCoefficients : MvPolynomial σ ℂ ⊗[ℂ] V ≃ₗ[ℂ] (σ →₀ ℕ) →₀ V :=
  TensorProduct.equivFinsuppOfBasisLeft (MvPolynomial.basisMonomials σ ℂ)

/-- A linear map on the coefficients. -/
theorem monomialCoefficients_lTensor (f : V →ₗ[ℂ] W) (O : MvPolynomial σ ℂ ⊗[ℂ] V)
    (m : σ →₀ ℕ) : monomialCoefficients (f.lTensor _ O) m = f (monomialCoefficients O m) := by
  induction O using TensorProduct.inductionOn with
  | tmul O v =>
    have h1 := TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply
      (MvPolynomial.basisMonomials σ ℂ) O (f v) m
    have h2 := TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply
      (MvPolynomial.basisMonomials σ ℂ) O v m
    exact h1.trans ((map_smul f _ v).symm.trans (congrArg f h2.symm))
  | add O Q hO hQ => simp only [map_add, Finsupp.add_apply, hO, hQ]

end Polynomials

end HTProof
end
