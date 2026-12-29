module

public import HTProof.Fields.ThetaOutput
public import Mathlib.Data.Matrix.Basis

/-!
# The odd parameter and its coefficient

Layer F, for statement D1 of `SPEC.md`: the algebra of the parameters. No coupling appears here. Let
`σ : R → R` be a homomorphism, the parity of an algebra `R`. The algebra `R[θ]` with a new odd
parameter has the relations `θ² = 0` and `θ r = σ(r) θ`. It is realized by upper triangular
matrices: `a + b θ` has the diagonal entries `a`, `σ(a)` and the upper right entry `b`. So the
coefficient `b` of `θ` on the right is a linear map (`rightCoeff`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.OddExtension

open Graph Koszul TensorProduct LoopPolynomial
open scoped Classical

variable {R M : Type} [Ring R] [Algebra ℂ R] [AddCommGroup M] [Module ℂ M]

/-- The matrices with two rows and columns over `R`. -/
abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

variable (σ : R →ₐ[ℂ] R)

/-- An element `r` of `R` as the diagonal matrix with the entries `r` and `σ(r)`. -/
def includeBase : R →ₐ[ℂ] Mat R :=
  (Matrix.diagonalAlgHom ℂ).comp (AlgHom.pi (A := fun _ : Fin 2 => R)
    ![AlgHom.id ℂ R,σ])

theorem include_apply (r : R) : includeBase σ r = Matrix.diagonal ![r,σ r] := by
  change Matrix.diagonal (fun i => (![AlgHom.id ℂ R,σ] i) r) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The odd parameter `θ`: the matrix with the upper right entry one and the others zero. -/
def theta (R : Type) [Ring R] : Mat R := Matrix.single 0 1 1

/-- The coefficient `b` in `a + b θ`. -/
def rightCoeff (R : Type) [Ring R] [Algebra ℂ R] : Mat R →ₗ[ℂ] R :=
  Matrix.entryLinearMap ℂ R 0 1

omit [Algebra ℂ R] in
theorem theta_sq : (theta R)^2 = 0 := by
  simp [theta,pow_two]

/-- Moving `θ` past an element of `R` changes it by the parity. -/
theorem theta_mul (r : R) :
    theta R * includeBase σ r = includeBase σ (σ r) * theta R := by
  ext i j
  rw [include_apply,include_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [theta,Matrix.single]

theorem rightCoeff_base (r : R) : rightCoeff R (includeBase σ r) = 0 := by
  rw [rightCoeff,Matrix.entryLinearMap_apply,include_apply,Matrix.diagonal_apply_ne _ (by decide)]

theorem rightCoeff_mul (r : R) : rightCoeff R (includeBase σ r * theta R) = r := by
  rw [rightCoeff,Matrix.entryLinearMap_apply,include_apply,Matrix.diagonal_mul]
  simp [theta]

/-- The product in `R[θ]`. -/
theorem product (a b x y : R) :
    (includeBase σ a + includeBase σ b * theta R) *
      (includeBase σ x + includeBase σ y * theta R) =
    includeBase σ (a*x) + includeBase σ (a*y + b*σ x) * theta R := by
  have he : theta R * theta R = 0 := by rw [← pow_two,theta_sq]
  rw [add_mul,mul_add,mul_add,mul_assoc (includeBase σ b),theta_mul,
    mul_assoc (includeBase σ b),← mul_assoc (theta R),theta_mul,mul_assoc _ (theta R),he]
  simp only [map_add,map_mul,mul_zero,add_zero,add_mul,mul_assoc,add_assoc]

/-- An element `a + b θ` is zero only if `a` and `b` are. -/
theorem faithful (a b : R) (h : includeBase σ a + includeBase σ b * theta R = 0) :
    a = 0 ∧ b = 0 := by
  have hb := congrArg (rightCoeff R) h
  rw [map_add,rightCoeff_base,rightCoeff_mul,zero_add,map_zero] at hb
  rw [hb,map_zero,zero_mul,add_zero,include_apply] at h
  have ha := congrArg (fun x : Mat R => x 0 0) h
  exact ⟨by simpa using ha,hb⟩

/-- An even element of `R` which commutes with `R` commutes with `R[θ]`. -/
theorem central {h : R} (he : σ h = h) (hh : ∀ x, Commute h x) (y : Mat R) :
    Commute (includeBase σ h) y := by
  rw [include_apply,he]
  show _ * y = y * _
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> exact (hh _).eq

theorem oddAgainst {n : ℕ} (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)
    (ht : ∀ i, σ (r i) = (-1 : ℂ)^t i • r i) :
    OddAgainst t (includeBase σ ∘ r) (theta R) := by
  intro i
  rw [Function.comp_apply,theta_mul,ht,map_smul,smul_mul_assoc]

/-- The coefficient of `θ` of the product of `x` with `θ` from the right is `x`. -/
theorem tensor_coeff (x : M ⊗[ℂ] R) :
    (rightCoeff R).lTensor M
      (times (theta R) ((includeBase σ).toLinearMap.lTensor M x)) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul x r =>
    rw [LinearMap.lTensor_tmul,times_tmul,LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,
      rightCoeff_mul]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

end HTProof.Pairing.OddExtension
end
