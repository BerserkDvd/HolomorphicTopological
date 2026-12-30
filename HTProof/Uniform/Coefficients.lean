module

public import HTProof.Fields.OddParameters
public import HTProof.Fields.ParameterCoefficient
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The variables of the genus and of the empty words

Layer F, for section 8 of `SPEC.md`. The coefficients of the uniform couplings are polynomials in an even variable `ħ²`
and in even variables `ν_a`, one for every type `a` of indices, with coefficients in the parameters `R`. This algebra is
`Coeff A R`. The variable `ν_a` stands for the trace of the unit matrix of the type `a`, a boundary without fields.

For parameters `P` with the loop parameter `ħ`, and for `N a` indices of the type `a`, the homomorphism
`Coeff.value P N` maps `ħ²` to `ħ²` and `ν_a` to `ħ N_a`. An element is zero if all these values for complex `ħ ≠ 0`
and all large `N` are zero (`Coeff.eq_zero_of_values`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Pairing Pairing.Koszul MvPolynomial TensorProduct
open scoped Classical

/-- **The polynomials in `ħ²` and in the variables `ν_a`** with coefficients in `R`. The variable `ħ²` has the index
`none`, and `ν_a` has the index `some a`. -/
abbrev Coeff (A R : Type) [Ring R] [Algebra ℂ R] := MvPolynomial (Option A) ℂ ⊗[ℂ] R

/-- An even parameter is central. -/
theorem _root_.HTProof.Pairing.Parameters.commute_of_even {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {ħ : R}
    (he : P.parity ħ = ħ) (x : R) : Commute ħ x := by
  have h0 : eigen P.parity 0 ħ := by rw [eigen, he, pow_zero, one_smul]
  have h1 {n : ℕ} {y : R} (hy : eigen P.parity n y) : Commute ħ y := by
    have h := P.graded h0 hy
    rwa [interchange, zero_mul, pow_zero, one_smul] at h
  have h2 := (h1 (OddExtension.sum_parts P.parity P.invol x).1).add_right
    (h1 (OddExtension.sum_parts P.parity P.invol x).2)
  rw [add_add_sub_cancel, ← two_smul ℂ] at h2
  have h3 := h2.smul_right (2 : ℂ)⁻¹
  rwa [inv_smul_smul₀ two_ne_zero] at h3

/-- **The parameters with another loop parameter** `ħ`, an even element of `R`. -/
def _root_.HTProof.Pairing.Parameters.atLoop {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (ħ : R)
    (he : P.parity ħ = ħ) : Parameters R :=
  { P with hbar := ħ, central := P.commute_of_even he, even := he }

/-- The parameters with a complex number as loop parameter. -/
def _root_.HTProof.Pairing.Parameters.atNumber {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (ħ : ℂ) :
    Parameters R :=
  P.atLoop (algebraMap ℂ R ħ) (P.parity.commutes ħ)

namespace Coeff

variable {A R : Type} [Ring R] [Algebra ℂ R]

/-- The variable `ħ²`. -/
def genus : Coeff A R := X none ⊗ₜ 1

/-- The variable `ν_a`. -/
def empty (a : A) : Coeff A R := X (some a) ⊗ₜ 1

theorem commute_poly (f : MvPolynomial (Option A) ℂ) (x : Coeff A R) : Commute (f ⊗ₜ (1 : R)) x := by
  induction x using TensorProduct.inductionOn with
  | tmul g r =>
    change _ * _ = _ * _
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_comm]
  | add x y hx hy => exact hx.add_right hy

variable (P : Parameters R)

variable (A) in
/-- The parity of the coefficients. The variables are even. -/
def parity : Coeff A R →ₐ[ℂ] Coeff A R := Algebra.TensorProduct.map (AlgHom.id ℂ _) P.parity

theorem parity_tmul (f : MvPolynomial (Option A) ℂ) (r : R) : parity A P (f ⊗ₜ r) = f ⊗ₜ P.parity r := by
  rw [parity, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

variable (A) in
/-- The polynomials whose coefficients are in the ideal of the parameters. -/
def ideal : Submodule ℂ (Coeff A R) := LinearMap.range ((P.ideal.restrictScalars ℂ).subtype.lTensor _)

theorem tmul_mem_ideal (f : MvPolynomial (Option A) ℂ) {r : R} (hr : r ∈ P.ideal) : f ⊗ₜ r ∈ ideal A P :=
  ⟨f ⊗ₜ ⟨r, hr⟩, LinearMap.lTensor_tmul _ _ _ _⟩

theorem mul_mem_ideal (x : Coeff A R) {y : Coeff A R} (hy : y ∈ ideal A P) : x * y ∈ ideal A P := by
  obtain ⟨y, rfl⟩ := hy
  induction y using TensorProduct.inductionOn with
  | tmul g r =>
    induction x using TensorProduct.inductionOn with
    | tmul f s =>
      rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      exact tmul_mem_ideal P _ (P.ideal.mul_mem_left s r.2)
    | add x x' hx hx' => rw [add_mul]; exact add_mem hx hx'
  | add y y' hy hy' => rw [map_add, mul_add]; exact add_mem hy hy'

theorem parity_mem_ideal {x : Coeff A R} (hx : x ∈ ideal A P) : parity A P x ∈ ideal A P := by
  obtain ⟨x, rfl⟩ := hx
  induction x using TensorProduct.inductionOn with
  | tmul f r =>
    rw [LinearMap.lTensor_tmul, parity_tmul]
    exact tmul_mem_ideal P _ (P.stable _ r.2)
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

theorem parity_parity (x : Coeff A R) : parity A P (parity A P x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul f r => rw [parity_tmul, parity_tmul, P.invol r]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-! ## Values -/

variable (N : A → ℕ)

/-- The values of the variables: `ħ²`, and `ħ N_a` for `ν_a`. They are central. -/
def point : Option A → Subalgebra.center ℂ R
  | none => ⟨P.hbar, Subalgebra.mem_center_iff.mpr fun x => (P.central x).eq.symm⟩ ^ 2
  | some a => (N a : Subalgebra.center ℂ R) * ⟨P.hbar, Subalgebra.mem_center_iff.mpr fun x => (P.central x).eq.symm⟩

/-- **The value for given loop parameter and numbers of indices**: `ħ²` is `P.hbar ^ 2`, and `ν_a` is `N a * P.hbar`. -/
def value : Coeff A R →ₐ[ℂ] R :=
  Algebra.TensorProduct.lift ((Subalgebra.center ℂ R).val.comp (aeval (point P N))) (AlgHom.id ℂ R)
    fun f r => (Subalgebra.mem_center_iff.mp (aeval (point P N) f).2 r).symm

theorem value_tmul (f : MvPolynomial (Option A) ℂ) (r : R) :
    value P N (f ⊗ₜ r) = (aeval (point P N) f : Subalgebra.center ℂ R) * r := Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem value_genus : value P N genus = P.hbar ^ 2 := by
  rw [genus, value_tmul, aeval_X, mul_one]
  rfl

theorem value_empty (a : A) : value P N (empty a) = N a * P.hbar := by
  rw [empty, value_tmul, aeval_X, mul_one]
  exact congrArg (· * P.hbar) (map_natCast (Subalgebra.center ℂ R).val (N a))

theorem value_parity (x : Coeff A R) : P.parity (value P N x) = value P N (parity A P x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f r =>
    rw [parity_tmul, value_tmul, value_tmul, map_mul]
    congr 1
    have h (v : Option A) : P.parity (point P N v) = point P N v := by
      cases v with
      | none => exact (map_pow P.parity _ _).trans (congrArg (· ^ 2) P.even)
      | some a =>
        have h1 : ((point P N (some a) : Subalgebra.center ℂ R) : R) = N a * P.hbar :=
          congrArg (· * P.hbar) (map_natCast (Subalgebra.center ℂ R).val (N a))
        rw [h1, map_mul, map_natCast, P.even]
    induction f using MvPolynomial.induction_on with
    | C c => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact P.parity.commutes c
    | add f g hf hg => rw [map_add, Subalgebra.coe_add, map_add, hf, hg]
    | mul_X f v hf => rw [map_mul, aeval_X, Subalgebra.coe_mul, map_mul, hf, h]

theorem value_mem {x : Coeff A R} (hx : x ∈ ideal A P) : value P N x ∈ P.ideal := by
  obtain ⟨x, rfl⟩ := hx
  induction x using TensorProduct.inductionOn with
  | tmul f r =>
    rw [LinearMap.lTensor_tmul, value_tmul]
    exact P.ideal.mul_mem_left _ r.2
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

/-- A polynomial in `ħ²` and the `ν_a` is zero if its values at `ħ²` and `ħ N_a` are zero for all complex `ħ ≠ 0` and
all large integers `N_a`. Only finitely many of the integers have to be changed. -/
theorem poly_eq_zero (n : A → ℕ) (f : MvPolynomial (Option A) ℂ)
    (h : ∀ (ħ : ℂ) (N : A → ℕ), ħ ≠ 0 → (∀ a, n a ≤ N a) → {a | N a ≠ n a}.Finite →
      MvPolynomial.eval (fun v => v.elim (ħ ^ 2) fun a => N a * ħ) f = 0) : f = 0 := by
  -- the polynomial in `ħ` and the `N_a`
  let g : MvPolynomial (Option A) ℂ := aeval (fun v => v.elim (X none ^ 2) fun a => X (some a) * X none) f
  have hg (x : Option A → ℂ) : MvPolynomial.eval x g =
      MvPolynomial.eval (fun v => v.elim (x none ^ 2) fun a => x (some a) * x none) f := by
    have h1 := eval_aeval x (fun v : Option A => v.elim (X none ^ 2) fun a => X (some a) * X none) f
    refine h1.trans (congrArg (fun y => MvPolynomial.eval y f) (funext fun v => ?_))
    cases v <;> simp
  have h0 : g = 0 := by
    refine funext_set (fun v => v.elim {0}ᶜ fun a => Set.range fun m : ℕ => ((n a + m : ℕ) : ℂ)) (fun v => ?_)
      fun x hx => ?_
    · cases v with
      | none => exact (Set.finite_singleton (0 : ℂ)).infinite_compl
      | some a =>
        exact Set.infinite_range_of_injective fun m m' h2 => Nat.add_left_cancel (Nat.cast_injective h2)
    · have h2 : x none ≠ 0 := hx none trivial
      choose m hm using fun a => hx (some a) trivial
      rw [hg, map_zero]
      -- only the variables of `f` matter
      let N (a : A) : ℕ := if some a ∈ f.vars then n a + m a else n a
      refine Eq.trans (eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl) (h (x none) N h2 (fun a => ?_) ?_)
      · cases v with
        | none => rfl
        | some a =>
          change x (some a) * x none = (N a : ℂ) * x none
          rw [← hm a, show N a = n a + m a from ite_eq_left hv]
      · dsimp only [N]
        split_ifs
        · exact Nat.le_add_right _ _
        · exact le_rfl
      · refine (f.vars.finite_toSet.preimage (Option.some_injective A).injOn).subset fun a ha => ?_
        by_contra h3
        exact ha (ite_eq_right h3)
  refine funext_set (fun v => v.elim {0}ᶜ fun _ => Set.univ) (fun v => ?_) fun x hx => ?_
  · cases v with
    | none => exact (Set.finite_singleton (0 : ℂ)).infinite_compl
    | some a => exact Set.infinite_univ
  · have h2 : x none ≠ 0 := hx none trivial
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x none) two_pos
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact h2 (by rw [← hz]; simp)
    have h3 := hg fun v => v.elim z fun a => x (some a) / z
    rw [h0, map_zero] at h3
    rw [map_zero, h3]
    refine congrArg (fun y => MvPolynomial.eval y f) (funext fun v => ?_)
    cases v with
    | none => exact hz.symm
    | some a => exact (div_mul_cancel₀ _ hz0).symm

/-- **The values determine the element**, also for coefficients in a tensor product. It is enough to know them for
complex loop parameters `ħ ≠ 0` and for numbers of indices which are not smaller than given numbers and different from
them for finitely many types. -/
theorem eq_zero_of_values {M : Type} [AddCommGroup M] [Module ℂ M] (n : A → ℕ) (x : M ⊗[ℂ] Coeff A R)
    (h : ∀ (ħ : ℂ) (N : A → ℕ), ħ ≠ 0 → (∀ a, n a ≤ N a) → {a | N a ≠ n a}.Finite →
      (value (P.atNumber ħ) N).toLinearMap.lTensor M x = 0) : x = 0 := by
  let E : M ⊗[ℂ] Coeff A R ≃ₗ[ℂ] MvPolynomial (Option A) ℂ ⊗[ℂ] (M ⊗[ℂ] R) := TensorProduct.leftComm ℂ M _ R
  refine E.map_eq_zero_iff.mp (parameterCoeff_ext fun w => poly_eq_zero n _ fun ħ N h1 h2 h3 => ?_)
  have key (x : M ⊗[ℂ] Coeff A R) : MvPolynomial.eval (fun v : Option A => v.elim (ħ ^ 2) fun a => (N a : ℂ) * ħ)
      (parameterCoeff w (E x)) = w ((value (P.atNumber ħ) N).toLinearMap.lTensor M x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m c =>
      induction c using TensorProduct.inductionOn with
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul f r =>
        have h3 : (aeval (point (P.atNumber ħ) N) f : Subalgebra.center ℂ R) =
            algebraMap ℂ _ (MvPolynomial.eval (fun v : Option A => v.elim (ħ ^ 2) fun a => (N a : ℂ) * ħ) f) := by
          have h4 := comp_aeval_apply (fun v : Option A => v.elim (ħ ^ 2) fun a => (N a : ℂ) * ħ)
            (Algebra.ofId ℂ (Subalgebra.center ℂ R)) f
          refine Eq.trans (congrArg (fun y => aeval y f) (funext fun v => ?_)) h4.symm
          cases v with
          | none => exact Subtype.ext (map_pow (algebraMap ℂ R) ħ 2).symm
          | some a =>
            refine Subtype.ext ?_
            change ((N a : Subalgebra.center ℂ R) : R) * algebraMap ℂ R ħ = algebraMap ℂ R (N a * ħ)
            rw [map_mul, map_natCast]
            exact congrArg (· * _) (map_natCast (Subalgebra.center ℂ R).val (N a))
        rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, value_tmul, h3]
        change MvPolynomial.eval _ (parameterCoeff w (f ⊗ₜ (m ⊗ₜ r))) = w (m ⊗ₜ (algebraMap ℂ R _ * r))
        rw [parameterCoeff_tmul, ← Algebra.smul_def, tmul_smul, smul_eval, map_smul, smul_eq_mul, mul_comm]
  rw [key, h ħ N h1 h2 h3, map_zero]

end Coeff

end HTProof.Uniform
end
