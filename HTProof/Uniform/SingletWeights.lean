module

public import HTProof.Fields.CoefficientFactors
public import HTProof.Uniform.Coefficients
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.RingTheory.Flat.Basic

/-!
# The powers of `κ` for fields without indices

Layer F, for statement M8 of `SPEC.md`, section 8. Let `o` be the type of which there is exactly one index, and let
`κ` be an even parameter with `κ² = ħ`. A product of `b` closed words and `n` singlets with the coefficient
`ħ^(2g) ∏ ν_a^(h_a) r` has the value `κ^(4g + 2b + 2∑h_a + n - 2) ∏ N_a^(h_a) r`, and `ν_o` has the value `1`. The
numbers `b` and `n` enter only in the combination `j = 2b + n`. For given `j` the value of the coefficient is a linear
function `singletWeight κ N o j` (`singletWeight_monomial`). There is no negative power of `κ`: it is a polynomial in
`κ`, times `κ^j`, divided by `κ²`. For `j = 1` this needs that the coefficient has no constant term, which is the
condition `Allowed o j c`.

* `Coeff.atOne o` puts `ν_o = 1`, and `Coeff.constant` is the constant term of a polynomial in `ħ²` and the `ν_a`.
* `singletWeight_collect`: the value of a product of coefficients, times the weight of a surface, is the product of the
  values, if the powers of `κ` fit together.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Pairing Pairing.Koszul TensorProduct
open scoped Classical

variable {A R : Type} [Ring R] [Algebra ℂ R]

/-- An even parameter as an element of the center. -/
def _root_.HTProof.Pairing.Parameters.evenCentral (P : Parameters R) (κ : R) (hκ : P.parity κ = κ) :
    Subalgebra.center ℂ R := ⟨κ, Subalgebra.mem_center_iff.mpr fun x => (P.commute_of_even hκ x).eq.symm⟩

/-- The square of an even parameter is even. -/
theorem _root_.HTProof.Pairing.Parameters.parity_sq (P : Parameters R) {κ : R} (hκ : P.parity κ = κ) :
    P.parity (κ ^ 2) = κ ^ 2 := by rw [map_pow, hκ]

/-! ## The variable of the type with one index, and the constant term -/

namespace Coeff

/-- The homomorphism `ν_o ↦ 1` of the polynomials in `ħ²` and the `ν_a`. -/
abbrev oneAt (o : A) : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ :=
  MvPolynomial.aeval fun v => if v = some o then 1 else MvPolynomial.X v

theorem oneAt_oneAt (o : A) (f : MvPolynomial (Option A) ℂ) : oneAt o (oneAt o f) = oneAt o f := by
  have h : (oneAt o).comp (oneAt o) = oneAt o := MvPolynomial.algHom_ext fun v => by
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    split_ifs with hv
    · exact map_one _
    · rw [MvPolynomial.aeval_X, ite_eq_right hv]
  exact DFunLike.congr_fun h f

/-- **The value at `ν_o = 1`.** -/
def atOne (o : A) : Coeff A R →ₐ[ℂ] Coeff A R := Algebra.TensorProduct.map (oneAt o) (AlgHom.id ℂ R)

theorem atOne_tmul (o : A) (f : MvPolynomial (Option A) ℂ) (r : R) : atOne o (f ⊗ₜ[ℂ] r) = oneAt o f ⊗ₜ[ℂ] r := by
  rw [atOne, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

theorem atOne_atOne (o : A) (c : Coeff A R) : atOne o (atOne o c) = atOne o c := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul f r => rw [atOne_tmul, atOne_tmul, oneAt_oneAt]

/-- The constant term, that is, the value at `ħ² = 0` and `ν = 0`. -/
def constant : Coeff A R →ₐ[ℂ] R := Algebra.TensorProduct.lift
  ((Algebra.ofId ℂ R).comp (MvPolynomial.aeval fun _ => (0 : ℂ))) (AlgHom.id ℂ R)
    fun f r => Algebra.commutes (MvPolynomial.aeval (fun _ => (0 : ℂ)) f) r

theorem constant_tmul (f : MvPolynomial (Option A) ℂ) (r : R) :
    constant (f ⊗ₜ[ℂ] r) = (MvPolynomial.aeval (fun _ => (0 : ℂ)) f : ℂ) • r :=
  (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (Algebra.smul_def _ _).symm

variable (P : Parameters R)

theorem parity_atOne (o : A) (c : Coeff A R) : parity A P (atOne o c) = atOne o (parity A P c) := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f r => rw [atOne_tmul, parity_tmul, parity_tmul, atOne_tmul]

theorem atOne_mem_ideal (o : A) {c : Coeff A R} (hc : c ∈ ideal A P) : atOne o c ∈ ideal A P := by
  obtain ⟨x, rfl⟩ := hc
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul f r => rw [LinearMap.lTensor_tmul, atOne_tmul]; exact tmul_mem_ideal P _ r.2

end Coeff

/-! ## Polynomials in `κ` -/

section Powers

/-- The polynomial in `κ` for a polynomial in `ħ²` and the `ν_a`: `ħ²` is `κ⁴`, `ν_a` is `N_a κ²` for `a ≠ o`, and `ν_o`
is `1`. -/
def powers (N : A → ℕ) (o : A) : MvPolynomial (Option A) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun v => v.elim (Polynomial.X ^ 4) fun a =>
    if a = o then 1 else (N a : Polynomial ℂ) * Polynomial.X ^ 2

/-- The polynomial in `κ` with coefficients in the parameters. -/
def powersMap (N : A → ℕ) (o : A) : Coeff A R →ₐ[ℂ] Polynomial ℂ ⊗[ℂ] R :=
  Algebra.TensorProduct.map (powers N o) (AlgHom.id ℂ R)

theorem powersMap_tmul (N : A → ℕ) (o : A) (f : MvPolynomial (Option A) ℂ) (r : R) :
    powersMap N o (f ⊗ₜ[ℂ] r) = powers N o f ⊗ₜ[ℂ] r := by
  rw [powersMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

theorem powersMap_atOne (N : A → ℕ) (o : A) (c : Coeff A R) :
    powersMap N o (Coeff.atOne o c) = powersMap N o c := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f r =>
    rw [Coeff.atOne_tmul, powersMap_tmul, powersMap_tmul]
    refine congrArg (· ⊗ₜ[ℂ] r) ?_
    have h : (powers N o).comp (MvPolynomial.aeval fun v => if v = some o then 1 else MvPolynomial.X v) =
        powers N o := MvPolynomial.algHom_ext fun v => by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
      split_ifs with hv
      · rw [map_one, hv, powers, MvPolynomial.aeval_X]
        exact (ite_eq_left rfl).symm
      · rfl
    exact DFunLike.congr_fun h f

variable (R) in
/-- The power `κ^m`. -/
def monomialAt (m : ℕ) : Polynomial ℂ ⊗[ℂ] R := (Polynomial.X ^ m : Polynomial ℂ) ⊗ₜ[ℂ] 1

theorem monomialAt_mul (m m' : ℕ) : monomialAt R m * monomialAt R m' = monomialAt R (m + m') := by
  rw [monomialAt, monomialAt, monomialAt, Algebra.TensorProduct.tmul_mul_tmul, mul_one, pow_add]

theorem monomialAt_mul_assoc (m m' : ℕ) (x : Polynomial ℂ ⊗[ℂ] R) :
    monomialAt R m * (monomialAt R m' * x) = monomialAt R (m + m') * x := by rw [← mul_assoc, monomialAt_mul]

theorem commute_scalar (f : Polynomial ℂ) (x : Polynomial ℂ ⊗[ℂ] R) : Commute (f ⊗ₜ[ℂ] (1 : R)) x := by
  induction x using TensorProduct.inductionOn with
  | tmul g r =>
    change _ * _ = _ * _
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_comm]
  | add x y hx hy => exact hx.add_right hy

/-- A power of `κ` can be cancelled in a polynomial. -/
theorem monomialAt_cancel (m : ℕ) {x y : Polynomial ℂ ⊗[ℂ] R} (h : monomialAt R m * x = monomialAt R m * y) :
    x = y := by
  let u : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ := LinearMap.mulLeft ℂ (Polynomial.X ^ m)
  have hu : Function.Injective u := fun p p' h => mul_left_cancel₀ (pow_ne_zero m Polynomial.X_ne_zero) h
  have h1 (x : Polynomial ℂ ⊗[ℂ] R) : u.rTensor R x = monomialAt R m * x := by
    induction x using TensorProduct.inductionOn with
    | tmul g r =>
      rw [LinearMap.rTensor_tmul, monomialAt, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
  exact Module.Flat.rTensor_preserves_injective_linearMap u hu (by rw [h1, h1, h])

/-- Division of a polynomial in `κ` by `κ²`, where the terms of the order less than two are left out. -/
def lower : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ where
  toFun p := p.divX.divX
  map_add' p p' := by rw [Polynomial.divX_add, Polynomial.divX_add]
  map_smul' z p := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.divX_C_mul, Polynomial.divX_C_mul, ← Polynomial.smul_eq_C_mul,
      RingHom.id_apply]

theorem lower_square (p : Polynomial ℂ) : lower (Polynomial.X ^ 2 * p) = p := by
  have h (p : Polynomial ℂ) : (Polynomial.X * p).divX = p := by
    ext n
    rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]
  change (Polynomial.X ^ 2 * p).divX.divX = p
  rw [pow_two, mul_assoc, h, h]

/-- The value of a polynomial in `κ`. -/
def powersAt (κ : Subalgebra.center ℂ R) : Polynomial ℂ ⊗[ℂ] R →ₐ[ℂ] R := Algebra.TensorProduct.lift
  ((Subalgebra.center ℂ R).val.comp (Polynomial.aeval κ)) (AlgHom.id ℂ R)
    fun f r => (Subalgebra.mem_center_iff.mp (Polynomial.aeval κ f).2 r).symm

theorem powersAt_tmul (κ : Subalgebra.center ℂ R) (f : Polynomial ℂ) (r : R) :
    powersAt κ (f ⊗ₜ[ℂ] r) = (Polynomial.aeval κ f : Subalgebra.center ℂ R) * r :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem powersAt_monomial (κ : Subalgebra.center ℂ R) (m : ℕ) : powersAt κ (monomialAt R m) = (κ : R) ^ m := by
  rw [monomialAt, powersAt_tmul, map_pow, Polynomial.aeval_X, mul_one]
  rfl

end Powers

/-! ## The weights -/

section Weight

variable (κ : Subalgebra.center ℂ R) (N : A → ℕ) (o : A)

/-- **The value of a coefficient** for a product of `b` closed words and `n` singlets with `j = 2b + n`. Here `N a` is
the number of the indices of the type `a ≠ o`. -/
def singletWeight (j : ℕ) : Coeff A R →ₗ[ℂ] R := (powersAt κ).toLinearMap ∘ₗ
  (lower ∘ₗ LinearMap.mulLeft ℂ (Polynomial.X ^ j)).rTensor R ∘ₗ (powersMap N o).toLinearMap

variable {κ N o}

theorem singletWeight_apply (j : ℕ) (c : Coeff A R) : singletWeight κ N o j c =
    powersAt κ ((lower ∘ₗ LinearMap.mulLeft ℂ (Polynomial.X ^ j)).rTensor R (powersMap N o c)) := rfl

/-- The value of a coefficient, if the polynomial in `κ` can be divided by `κ²`. -/
theorem singletWeight_eq {j : ℕ} {c : Coeff A R} {d : Polynomial ℂ ⊗[ℂ] R}
    (h : monomialAt R j * powersMap N o c = monomialAt R 2 * d) : singletWeight κ N o j c = powersAt κ d := by
  have h1 (x : Polynomial ℂ ⊗[ℂ] R) : (lower ∘ₗ LinearMap.mulLeft ℂ (Polynomial.X ^ j)).rTensor R x =
      lower.rTensor R (monomialAt R j * x) := by
    induction x using TensorProduct.inductionOn with
    | tmul g r =>
      rw [LinearMap.rTensor_tmul, monomialAt, Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul]
      rfl
    | add x y hx hy => rw [map_add, hx, hy, mul_add, map_add]
  have h2 (x : Polynomial ℂ ⊗[ℂ] R) : lower.rTensor R (monomialAt R 2 * x) = x := by
    induction x using TensorProduct.inductionOn with
    | tmul g r => rw [monomialAt, Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul, lower_square]
    | add x y hx hy => rw [mul_add, map_add, hx, hy]
  rw [singletWeight_apply, h1, h, h2]

/-- For `j ≥ 2` the value is `κ^(j-2)` times the value at `ħ² = κ⁴`, `ν_a = N_a κ²` and `ν_o = 1`. -/
theorem singletWeight_of_two_le {j : ℕ} (hj : 2 ≤ j) (c : Coeff A R) :
    singletWeight κ N o j c = (κ : R) ^ (j - 2) * powersAt κ (powersMap N o c) := by
  rw [singletWeight_eq (d := monomialAt R (j - 2) * powersMap N o c)
    (by rw [← mul_assoc, monomialAt_mul, Nat.add_sub_of_le hj]), map_mul, powersAt_monomial]

theorem singletWeight_atOne (j : ℕ) (c : Coeff A R) :
    singletWeight κ N o j (Coeff.atOne o c) = singletWeight κ N o j c := by
  rw [singletWeight_apply, powersMap_atOne, singletWeight_apply]

/-- **The powers of `κ`.** The value of `ħ^(2g) ∏ ν_a^(h_a) r` is `κ^(4g + 2∑h_a + j - 2) ∏ N_a^(h_a) r`, where the
products and the sum are over the types `a ≠ o`. The exponent is not negative: for `j = 1` one of the numbers `g` and
`h_a` has to be positive. -/
theorem singletWeight_monomial (j g : ℕ) (h : A →₀ ℕ) (h0 : h o = 0) (r : R)
    (hj : 2 ≤ 4 * g + 2 * (h.sum fun _ k => k) + j) :
    singletWeight κ N o j ((MvPolynomial.X none ^ g * h.prod fun a k => MvPolynomial.X (some a) ^ k) ⊗ₜ[ℂ] r) =
      (κ : R) ^ (4 * g + 2 * (h.sum fun _ k => k) + j - 2) * ((h.prod fun a k => N a ^ k : ℕ) * r) := by
  have h1 : powers N o (MvPolynomial.X none ^ g * h.prod fun a k => MvPolynomial.X (some a) ^ k) =
      ((h.prod fun a k => N a ^ k : ℕ) : Polynomial ℂ) * Polynomial.X ^ (4 * g + 2 * (h.sum fun _ k => k)) := by
    rw [map_mul, map_pow, powers, MvPolynomial.aeval_X, Finsupp.prod, map_prod, Finsupp.prod, Finsupp.sum,
      Nat.cast_prod, pow_add, pow_mul, pow_mul, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun a ha => ?_)
    have h2 : a ≠ o := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp ha h0
    rw [map_pow, MvPolynomial.aeval_X, Option.elim_some, ite_eq_right h2, mul_pow, Nat.cast_pow]
  have h3 : j + (4 * g + 2 * (h.sum fun _ k => k)) = 2 + (4 * g + 2 * (h.sum fun _ k => k) + j - 2) := by omega
  rw [singletWeight_eq (d := ((((h.prod fun a k => N a ^ k : ℕ) : Polynomial ℂ) *
    Polynomial.X ^ (4 * g + 2 * (h.sum fun _ k => k) + j - 2)) ⊗ₜ[ℂ] r)), powersAt_tmul, map_mul, map_natCast, map_pow,
    Polynomial.aeval_X, mul_comm ((_ : ℕ) : Subalgebra.center ℂ R), Subalgebra.coe_mul, mul_assoc]
  · exact congrArg (_ * ·) (congrArg (· * r) (map_natCast (Subalgebra.center ℂ R).val _))
  · rw [powersMap_tmul, h1, monomialAt, monomialAt, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_left_comm, mul_left_comm (Polynomial.X ^ 2), ← pow_add, ← pow_add, h3]

/-- **The coefficients which are allowed** for `j = 2b + n`. The number `j` is not zero, and for `j = 1`, a single
singlet without words, the constant term is zero. -/
def Allowed (o : A) (j : ℕ) (c : Coeff A R) : Prop := 1 ≤ j ∧ (j = 1 → Coeff.constant (Coeff.atOne o c) = 0)

variable (N) in
/-- A coefficient without constant term gives a polynomial in `κ` which can be divided by `κ`. -/
theorem exists_divided (c : Coeff A R) (h : Coeff.constant (Coeff.atOne o c) = 0) :
    ∃ d, powersMap N o c = monomialAt R 1 * d := by
  have h1 (c : Coeff A R) : ∃ d, powersMap N o c = monomialAt R 1 * d + 1 ⊗ₜ[ℂ] Coeff.constant (Coeff.atOne o c) := by
    induction c using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨d, hd⟩ := hx
      obtain ⟨d', hd'⟩ := hy
      refine ⟨d + d', ?_⟩
      rw [map_add, hd, hd', map_add, map_add, mul_add, tmul_add]
      abel
    | tmul f r =>
      refine ⟨(powers N o f).divX ⊗ₜ[ℂ] r, ?_⟩
      let u : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ :=
        MvPolynomial.aeval fun v => if v = some o then 1 else MvPolynomial.X v
      let z : MvPolynomial (Option A) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval fun _ => (0 : ℂ)
      have h2 : (Polynomial.aeval (0 : ℂ)).comp (powers N o) = z.comp u := MvPolynomial.algHom_ext fun v => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, powers, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        cases v with
        | none => simp [z]
        | some a =>
          by_cases ha : a = o
          · simp [ha, z]
          · simp [ha, z]
      have h3 : (powers N o f).coeff 0 = z (u f) := by
        rw [Polynomial.coeff_zero_eq_aeval_zero]
        exact DFunLike.congr_fun h2 f
      rw [powersMap_tmul, Coeff.atOne_tmul, Coeff.constant_tmul, monomialAt, pow_one,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, tmul_smul, smul_tmul', ← add_tmul]
      refine congrArg (· ⊗ₜ[ℂ] r) ?_
      rw [Polynomial.smul_eq_C_mul, mul_one, mul_comm]
      change _ = _ + Polynomial.C (z (u f))
      rw [← h3, Polynomial.divX_mul_X_add]
  obtain ⟨d, hd⟩ := h1 c
  exact ⟨d, by rw [hd, h, tmul_zero, add_zero]⟩

/-- For an allowed coefficient the polynomial in `κ` can be divided by `κ²`. -/
theorem Allowed.exists_divided (N : A → ℕ) {j : ℕ} {c : Coeff A R} (h : Allowed o j c) :
    ∃ d, monomialAt R j * powersMap N o c = monomialAt R 2 * d := by
  rcases h.1.eq_or_lt with rfl | hj
  · obtain ⟨d, hd⟩ := Uniform.exists_divided N c (h.2 rfl)
    exact ⟨d, by rw [hd, ← mul_assoc, monomialAt_mul]⟩
  · exact ⟨monomialAt R (j - 2) * powersMap N o c, by rw [← mul_assoc, monomialAt_mul, Nat.add_sub_of_le hj]⟩

/-- **The value of a product of coefficients.** Let the coefficients `c v` be allowed for the numbers `j v`, and let the
weight `S` of a surface be `z κ^m`. If the powers of `κ` fit together, the value of `S` times the product of the
coefficients is `z κ^(2l)` times the product of the values. -/
theorem singletWeight_collect {n : ℕ} {j : Fin n → ℕ} {c : Fin n → Coeff A R} (hc : ∀ v, Allowed o (j v) (c v))
    (f t : Fin n → ℕ) {S : Coeff A R} {z m l j' : ℕ} (hS : powersMap N o S = z • monomialAt R m)
    (h : 2 * n + j' + m = 2 + 2 * l + ∑ v, j v) :
    singletWeight κ N o j' (S * collect f t c Finset.univ) =
      z • ((κ : R) ^ (2 * l) * collect f t (fun v => singletWeight κ N o (j v) (c v)) Finset.univ) := by
  choose d hd using fun v => (hc v).exists_divided N
  have h1 : (fun v => singletWeight κ N o (j v) (c v)) = powersAt κ ∘ d := funext fun v => singletWeight_eq (hd v)
  have h2 (m : Fin n → ℕ) (y : Fin n → Polynomial ℂ ⊗[ℂ] R) : collect f t (fun v => monomialAt R (m v) * y v)
      Finset.univ = monomialAt R (∑ v, m v) * collect f t y Finset.univ := by
    rw [collect_central (z := fun v => monomialAt R (m v)) fun v s => commute_scalar _ s]
    refine congrArg (· * _) ?_
    have h3 (l : List (Fin n)) : (l.map fun v => monomialAt R (m v)).prod = monomialAt R (l.map m).sum := by
      induction l with
      | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.sum_nil, monomialAt, pow_zero,
          Algebra.TensorProduct.one_def]
      | cons v l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, monomialAt_mul]
    rw [h3, indices_univ, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [h1, ← collect_map, ← powersAt_monomial, ← map_mul, ← map_nsmul]
  refine singletWeight_eq (monomialAt_cancel (2 * n) ?_)
  have h4 : monomialAt R (2 * n) * collect f t d Finset.univ =
      monomialAt R (∑ v, j v) * powersMap N o (collect f t c Finset.univ) := by
    have h5 := h2 (fun _ => 2) d
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm n] at h5
    rw [← h5, ← funext hd, h2, collect_map]
    rfl
  rw [map_mul, hS, smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm]
  refine congrArg (z • ·) ?_
  rw [monomialAt_mul_assoc 2, monomialAt_mul_assoc (2 * n) (2 + 2 * l), add_comm (2 * n) (2 + 2 * l),
    ← monomialAt_mul_assoc (2 + 2 * l), h4, monomialAt_mul_assoc, monomialAt_mul_assoc, monomialAt_mul_assoc, ← h,
    add_assoc]

variable (P : Parameters R)

theorem singletWeight_mem {j : ℕ} {c : Coeff A R} (hc : c ∈ Coeff.ideal A P) : singletWeight κ N o j c ∈ P.ideal := by
  obtain ⟨x, rfl⟩ := hc
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul f r =>
    rw [LinearMap.lTensor_tmul, singletWeight_apply, powersMap_tmul, LinearMap.rTensor_tmul, powersAt_tmul]
    exact P.ideal.mul_mem_left _ r.2

theorem singletWeight_parity {κ : R} (hκ : P.parity κ = κ) (j : ℕ) (c : Coeff A R) :
    P.parity (singletWeight (P.evenCentral κ hκ) N o j c) =
      singletWeight (P.evenCentral κ hκ) N o j (Coeff.parity A P c) := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f r =>
    rw [Coeff.parity_tmul, singletWeight_apply, singletWeight_apply, powersMap_tmul, powersMap_tmul,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, powersAt_tmul, powersAt_tmul, map_mul]
    refine congrArg (· * _) ?_
    generalize (lower ∘ₗ LinearMap.mulLeft ℂ (Polynomial.X ^ j)) (powers N o f) = g
    induction g using Polynomial.induction_on' with
    | add g g' hg hg' => rw [map_add, Subalgebra.coe_add, map_add, hg, hg']
    | monomial m z =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Subalgebra.coe_mul, map_mul]
      refine congrArg₂ (· * ·) (P.parity.commutes z) ?_
      change P.parity (κ ^ m) = κ ^ m
      rw [map_pow, hκ]

end Weight

end HTProof.Uniform
end
