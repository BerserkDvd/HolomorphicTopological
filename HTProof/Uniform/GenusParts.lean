module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Basis
public import HTProof.Uniform.Blocks
public import HTProof.Uniform.EtaSquare

/-!
# The expansion in the genus

Layer F, for statements M3 and M4 of `SPEC.md`, section 8. A polynomial in `ħ²` and the `ν_a` is a finite sum of powers
of `ħ²` with coefficients in the polynomials in the `ν_a` (`Coeff.genusParts`). The value of such a coefficient at
`ν_a = λ_a` for even elements `λ_a` of the parameters is `Boundary.at`.

So a function of the number `b` of traces with values in the polynomials in `ħ²` and the `ν_a` is a finitely supported
function of the genus `k` and of `b` (`surfaceParts`). By `boundaryTotal_eq` its value at `ħ²` and `ν_a = ħ N_a`, with
the factor `ħ^(b-1)`, is the sum over `k` and `b` of `ħ^(2k+b-1)` times the values at `ν_a = ħ N_a`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Pairing TensorProduct
open scoped Classical

variable {A R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]

/-- **The polynomials in the variables `ν_a`** with coefficients in `R`. -/
abbrev Boundary (A R : Type) [Ring R] [Algebra ℂ R] := MvPolynomial A ℂ ⊗[ℂ] R

/-- The polynomials in `ħ²` and the `ν_a` as polynomials in `ħ²`. -/
def genusPolynomial (A : Type) : MvPolynomial (Option A) ℂ ≃ₗ[ℂ] (ℕ →₀ MvPolynomial A ℂ) :=
  (MvPolynomial.optionEquivLeft ℂ A).toLinearEquiv ≪≫ₗ
    ((Polynomial.basisMonomials (MvPolynomial A ℂ)).repr.restrictScalars ℂ)

theorem genusPolynomial_monomial (k : ℕ) (f : MvPolynomial A ℂ) :
    genusPolynomial A (MvPolynomial.X none ^ k * MvPolynomial.rename some f) = Finsupp.single k f := by
  have h : MvPolynomial.optionEquivLeft ℂ A (MvPolynomial.rename some f) = Polynomial.C f := by
    induction f using MvPolynomial.induction_on with
    | C z => rw [MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C]
    | add f g hf hg => rw [map_add, map_add, hf, hg, Polynomial.C_add]
    | mul_X f a hf => rw [map_mul, map_mul, hf, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.C_mul]
  have h1 : MvPolynomial.optionEquivLeft ℂ A (MvPolynomial.X none ^ k * MvPolynomial.rename some f) =
      f • Polynomial.basisMonomials (MvPolynomial A ℂ) k := by
    rw [map_mul, map_pow, MvPolynomial.optionEquivLeft_X_none, h, Polynomial.coe_basisMonomials,
      Polynomial.smul_monomial,
      smul_eq_mul, mul_one, Polynomial.X_pow_mul_C, Polynomial.C_mul_X_pow_eq_monomial]
  refine (congrArg (Polynomial.basisMonomials (MvPolynomial A ℂ)).repr h1).trans ?_
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

namespace Coeff

/-- **The coefficients of the powers of `ħ²`**, polynomials in the `ν_a`. -/
def genusParts : Coeff A R ≃ₗ[ℂ] (ℕ →₀ Boundary A R) :=
  TensorProduct.congr (genusPolynomial A) (LinearEquiv.refl ℂ R) ≪≫ₗ
    TensorProduct.finsuppLeft ℂ ℂ (MvPolynomial A ℂ) R ℕ

theorem genusParts_tmul (k : ℕ) (f : MvPolynomial A ℂ) (r : R) : genusParts
    ((MvPolynomial.X none ^ k * MvPolynomial.rename some f) ⊗ₜ[ℂ] r : Coeff A R) = Finsupp.single k (f ⊗ₜ[ℂ] r) := by
  rw [genusParts, LinearEquiv.trans_apply, TensorProduct.congr_tmul, genusPolynomial_monomial]
  exact (TensorProduct.finsuppLeft_apply_tmul _ _).trans (Finsupp.sum_single_index (by
    rw [zero_tmul, Finsupp.single_zero]))

/-- Two linear maps on the polynomials in `ħ²` and the `ν_a` are equal if they are on the products of a power of `ħ²`, a
polynomial in the `ν_a` and an element of `R`. -/
theorem ext_genus {M : Type*} [AddCommGroup M] [Module ℂ M] {u v : Coeff A R →ₗ[ℂ] M}
    (h : ∀ (k : ℕ) (f : MvPolynomial A ℂ) (r : R), u ((MvPolynomial.X none ^ k * MvPolynomial.rename some f) ⊗ₜ[ℂ] r) =
      v ((MvPolynomial.X none ^ k * MvPolynomial.rename some f) ⊗ₜ[ℂ] r)) : u = v := by
  have h1 : u.comp genusParts.symm.toLinearMap = v.comp genusParts.symm.toLinearMap := by
    refine Finsupp.lhom_ext fun k x => ?_
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [Finsupp.single_add, map_add, map_add, hx, hy]
    | tmul f r =>
      have h2 : genusParts.symm (Finsupp.single k (f ⊗ₜ[ℂ] r)) =
          ((MvPolynomial.X none ^ k * MvPolynomial.rename some f) ⊗ₜ[ℂ] r : Coeff A R) :=
        (LinearEquiv.symm_apply_eq _).mpr (genusParts_tmul k f r).symm
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h2, h]
  refine LinearMap.ext fun x => ?_
  have h2 := LinearMap.congr_fun h1 (genusParts x)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h2

end Coeff

/-! ## Values -/

/-- Even elements of the parameters as elements of the centre. -/
def boundaryPoint (P : Parameters R) (l : A → {r : R // P.parity r = r}) (a : A) : Subalgebra.center ℂ R :=
  ⟨(l a).1, Subalgebra.mem_center_iff.mpr fun x => (P.commute_of_even (l a).2 x).eq.symm⟩

/-- **The value of a polynomial in the `ν_a`** at `ν_a = λ_a`, for even elements `λ_a` of the parameters. -/
def Boundary.at (P : Parameters R) (l : A → {r : R // P.parity r = r}) : Boundary A R →ₐ[ℂ] R :=
  Algebra.TensorProduct.lift ((Subalgebra.center ℂ R).val.comp (MvPolynomial.aeval (boundaryPoint P l))) (AlgHom.id ℂ R)
    fun f r => (Subalgebra.mem_center_iff.mp (MvPolynomial.aeval (boundaryPoint P l) f).2 r).symm

theorem Boundary.at_tmul (P : Parameters R) (l : A → {r : R // P.parity r = r}) (f : MvPolynomial A ℂ) (r : R) :
    Boundary.at P l (f ⊗ₜ[ℂ] r) = (MvPolynomial.aeval (boundaryPoint P l) f : Subalgebra.center ℂ R) * r :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- The numbers `ħ N_a`. -/
def boundarySizes (P : Parameters R) (N : A → ℕ) (a : A) : {r : R // P.parity r = r} :=
  ⟨N a * P.hbar, by rw [map_mul, map_natCast, P.even]⟩

/-- The value at `ħ²` and `ν_a = ħ N_a` is the sum over the powers of `ħ²`. -/
theorem Coeff.value_eq_sum (P : Parameters R) (N : A → ℕ) (c : Coeff A R) : Coeff.value P N c =
    (Coeff.genusParts c).sum fun k x => P.hbar ^ (2 * k) * Boundary.at P (boundarySizes P N) x := by
  refine LinearMap.congr_fun (f := (Coeff.value P N).toLinearMap) (g := (Finsupp.lsum ℂ fun k =>
    (LinearMap.mulLeft ℂ (P.hbar ^ (2 * k))).comp (Boundary.at P (boundarySizes P N)).toLinearMap).comp
      Coeff.genusParts.toLinearMap) (Coeff.ext_genus fun k f r => ?_) c
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Coeff.genusParts_tmul, Finsupp.lsum_single, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, Coeff.value_tmul, Boundary.at_tmul, map_mul, Subalgebra.coe_mul,
    map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, LinearMap.mulLeft_apply, pow_mul, ← mul_assoc]
  refine congrArg (· * r) (congrArg₂ (· * ·) rfl ?_)
  refine congrArg (fun y => ((MvPolynomial.aeval y f : Subalgebra.center ℂ R) : R)) (funext fun a => Subtype.ext ?_)
  exact congrArg (· * P.hbar) (map_natCast (Subalgebra.center ℂ R).val (N a))

/-! ## Genus and number of traces -/

section Surfaces

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The expansion in the genus, with coefficients in `V`. -/
def genusExpansion : V ⊗[ℂ] Coeff A R ≃ₗ[ℂ] (ℕ →₀ V ⊗[ℂ] Boundary A R) :=
  TensorProduct.congr (LinearEquiv.refl ℂ V) Coeff.genusParts ≪≫ₗ TensorProduct.finsuppRight ℂ ℂ V (Boundary A R) ℕ

theorem genusExpansion_tmul (v : V) (c : Coeff A R) : genusExpansion (v ⊗ₜ[ℂ] c) =
    (Coeff.genusParts c).sum fun k x => Finsupp.single k (v ⊗ₜ[ℂ] x) := by
  rw [genusExpansion, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  exact TensorProduct.finsuppRight_apply_tmul _ _

theorem genusExpansion_apply (v : V) (c : Coeff A R) (k : ℕ) :
    genusExpansion (v ⊗ₜ[ℂ] c) k = v ⊗ₜ[ℂ] Coeff.genusParts c k := by
  rw [genusExpansion, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  exact TensorProduct.finsuppRight_apply_tmul_apply _ _ _

/-- **The part of the genus `k` with `b` traces**, as a function of the pair `(k, b)`. -/
def surfaceParts : (ℕ →₀ V ⊗[ℂ] Coeff A R) ≃ₗ[ℂ] (ℕ × ℕ →₀ V ⊗[ℂ] Boundary A R) :=
  Finsupp.mapRange.linearEquiv genusExpansion ≪≫ₗ (Finsupp.curryLinearEquiv ℂ).symm ≪≫ₗ
    Finsupp.domLCongr (Equiv.prodComm ℕ ℕ)

theorem surfaceParts_apply (y : ℕ →₀ V ⊗[ℂ] Coeff A R) (k b : ℕ) : surfaceParts y (k, b) = genusExpansion (y b) k := rfl

theorem surfaceParts_single (b k : ℕ) (v : V) (f : MvPolynomial A ℂ) (r : R) : surfaceParts
    (Finsupp.single b (v ⊗ₜ[ℂ] ((MvPolynomial.X none ^ k * MvPolynomial.rename some f) ⊗ₜ[ℂ] r : Coeff A R))) =
      Finsupp.single (k, b) (v ⊗ₜ[ℂ] (f ⊗ₜ[ℂ] r)) := by
  refine Finsupp.ext fun x => ?_
  obtain ⟨k', b'⟩ := x
  rw [surfaceParts_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hb : b = b'
  · rw [ite_eq_left hb, genusExpansion_apply, Coeff.genusParts_tmul, Finsupp.single_apply]
    by_cases hk : k = k'
    · rw [ite_eq_left hk, ite_eq_left (Prod.ext hk hb)]
    · rw [ite_eq_right hk, ite_eq_right fun h => hk (congrArg Prod.fst h), tmul_zero]
  · rw [ite_eq_right hb, ite_eq_right fun h => hb (congrArg Prod.snd h), map_zero, Finsupp.zero_apply]

/-- The value at `ν_a = ħ N_a` with the factor `ħ^(2k+b-1)`, for the genus `k` and `b` traces. -/
def surfaceValue (P : Parameters R) (N : A → ℕ) (x : ℕ × ℕ) : Boundary A R →ₗ[ℂ] R :=
  (LinearMap.mulLeft ℂ (P.hbar ^ (2 * x.1 + (x.2 - 1)))).comp (Boundary.at P (boundarySizes P N)).toLinearMap

/-- **The sum over the genus and the number of traces.** -/
theorem boundaryTotal_eq (P : Parameters R) (N : A → ℕ) (y : ℕ →₀ V ⊗[ℂ] Coeff A R) : boundaryTotal P N y =
    (surfaceParts y).sum fun x z => (surfaceValue P N x).lTensor V z := by
  refine LinearMap.congr_fun (f := boundaryTotal P N) (g := (Finsupp.lsum ℂ fun x => (surfaceValue P N x).lTensor
    V).comp
    (surfaceParts (V := V)).toLinearMap) (Finsupp.lhom_ext fun b z => ?_) y
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [Finsupp.single_add, map_add, map_add, hx, hy]
  | tmul v c =>
    let L : Coeff A R →ₗ[ℂ] (ℕ →₀ V ⊗[ℂ] Coeff A R) := (Finsupp.lsingle b).comp (TensorProduct.mk ℂ V (Coeff A R) v)
    refine LinearMap.congr_fun (f := (boundaryTotal P N).comp L) (g := ((Finsupp.lsum ℂ fun x =>
      (surfaceValue P N x).lTensor V).comp (surfaceParts (V := V)).toLinearMap).comp L)
        (Coeff.ext_genus fun k f r => ?_) c
    change boundaryTotal P N (Finsupp.single b (v ⊗ₜ[ℂ] _)) = Finsupp.lsum ℂ _
      (surfaceParts (Finsupp.single b (v ⊗ₜ[ℂ] _)))
    rw [surfaceParts_single, boundaryTotal, Finsupp.lsum_single, Finsupp.lsum_single, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, boundaryValue_apply, Coeff.value_eq_sum, Coeff.genusParts_tmul,
      Finsupp.sum_single_index (by rw [map_zero, mul_zero])]
    refine congrArg (v ⊗ₜ[ℂ] ·) ?_
    change _ = P.hbar ^ (2 * k + (b - 1)) * _
    rw [← mul_assoc, ← pow_add, add_comm (b - 1)]
    rfl

/-! ### Maps of the parameters -/

/-- A linear map of the parameters, for polynomials in the `ν_a` with coefficients in the parameters. -/
def Boundary.mapBy (u : R →ₗ[ℂ] S) : Boundary A R →ₗ[ℂ] Boundary A S := u.lTensor _

/-- The expansion in the genus commutes with the linear maps of the parameters. -/
theorem genusExpansion_mapBy (u : R →ₗ[ℂ] S) (z : V ⊗[ℂ] Coeff A R) (k : ℕ) :
    genusExpansion ((Coeff.mapBy u).lTensor V z) k = (Boundary.mapBy u).lTensor V (genusExpansion z k) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy, map_add]
  | tmul v c =>
    rw [LinearMap.lTensor_tmul, genusExpansion_apply, genusExpansion_apply, LinearMap.lTensor_tmul]
    refine congrArg (v ⊗ₜ[ℂ] ·) ?_
    refine LinearMap.congr_fun (f := ((Finsupp.lapply k).comp Coeff.genusParts.toLinearMap).comp (Coeff.mapBy u))
      (g := (Boundary.mapBy u).comp ((Finsupp.lapply k).comp Coeff.genusParts.toLinearMap))
        (Coeff.ext_genus fun j f r => ?_) c
    change Coeff.genusParts (Coeff.mapBy u _) k = Boundary.mapBy u (Coeff.genusParts _ k)
    rw [Coeff.mapBy_tmul, Coeff.genusParts_tmul, Coeff.genusParts_tmul, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs
    · exact (LinearMap.lTensor_tmul _ _ _ _).symm
    · rw [map_zero]

/-- A polynomial in the `ν_a` is zero if its values at all complex numbers are zero. -/
theorem Boundary.eq_zero_of_at (P : Parameters R) (z : V ⊗[ℂ] Boundary A R)
    (h : ∀ l : A → ℂ,
      (Boundary.at P fun a => ⟨algebraMap ℂ R (l a), P.parity.commutes _⟩).toLinearMap.lTensor V z = 0) :
    z = 0 := by
  let E : V ⊗[ℂ] Boundary A R ≃ₗ[ℂ] MvPolynomial A ℂ ⊗[ℂ] (V ⊗[ℂ] R) := TensorProduct.leftComm ℂ V _ R
  refine E.map_eq_zero_iff.mp (parameterCoeff_ext fun w => MvPolynomial.funext fun l => ?_)
  have key (z : V ⊗[ℂ] Boundary A R) : MvPolynomial.eval l (parameterCoeff w (E z)) =
      w ((Boundary.at P fun a => ⟨algebraMap ℂ R (l a), P.parity.commutes _⟩).toLinearMap.lTensor V z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v c =>
      induction c using TensorProduct.inductionOn with
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul f r =>
        have h1 : (MvPolynomial.aeval (boundaryPoint P fun a => ⟨algebraMap ℂ R (l a), P.parity.commutes _⟩) f :
            Subalgebra.center ℂ R) = algebraMap ℂ _ (MvPolynomial.eval l f) := by
          refine Eq.trans ?_ (MvPolynomial.comp_aeval_apply l (Algebra.ofId ℂ (Subalgebra.center ℂ R)) f).symm
          exact congrArg (fun y => MvPolynomial.aeval y f) (funext fun a => rfl)
        rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, Boundary.at_tmul, h1]
        change MvPolynomial.eval _ (parameterCoeff w (f ⊗ₜ (v ⊗ₜ r))) = w (v ⊗ₜ (algebraMap ℂ R _ * r))
        rw [parameterCoeff_tmul, ← Algebra.smul_def, tmul_smul, MvPolynomial.smul_eval, map_smul, smul_eq_mul, mul_comm]
  rw [key, h, map_zero, map_zero]

end Surfaces

end HTProof.Uniform
end
