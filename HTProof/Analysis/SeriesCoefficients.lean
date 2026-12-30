module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Power series over a ring which need not be commutative

Layer A of `SPEC.md`: no graph and no field appears here. The variables of the power series commute
with the coefficients.

* `coeffMap T`: a linear map `T` of the coefficients as a linear map of the power series.
* `series_eq_zero`: an additive map of power series is zero if it is zero on the constants and turns
  the variable into a power of the variable.
* `DoubleSeries A`: the power series in two variables `h` and `s`, and `term k r`, the coefficient
  of `h ^ k * s ^ r`. `doubleSeries_eq_zero` is the statement above for two variables.
* `squareVar`: the homomorphism which replaces the variable of the power series with coefficients in
  `A⟦X⟧` by `X ^ 2`.
-/

@[expose] public section
noncomputable section

namespace HTProof

open PowerSeries (coeff X)

/-! ## One variable -/

section One

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- A linear map of the coefficients as a linear map of the power series. -/
def coeffMap (T : A →ₗ[R] B) : PowerSeries A →ₗ[R] PowerSeries B where
  toFun f := .mk fun k => T (coeff k f)
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

@[simp] theorem coeff_coeffMap (T : A →ₗ[R] B) (k : ℕ) (f : PowerSeries A) :
    coeff k (coeffMap T f) = T (coeff k f) := by simp [coeffMap]

theorem coeffMap_X_mul (T : A →ₗ[R] B) (f : PowerSeries A) :
    coeffMap T (X * f) = X * coeffMap T f := by
  ext (_ | k) <;> simp [PowerSeries.coeff_succ_X_mul]

theorem coeffMap_C (T : A →ₗ[R] B) (a : A) :
    coeffMap T (PowerSeries.C a) = PowerSeries.C (T a) := by
  ext (_ | k) <;> simp [PowerSeries.coeff_C]

/-- An additive map of power series is zero if it is zero on the constants and turns the variable
into a power of the variable. -/
theorem series_eq_zero {E : PowerSeries A → PowerSeries B} (m : ℕ)
    (add : ∀ f g, E (f + g) = E f + E g) (var : ∀ f, E (X * f) = X ^ (m + 1) * E f)
    (const : ∀ a, E (PowerSeries.C a) = 0) (f : PowerSeries A) : E f = 0 := by
  refine PowerSeries.ext fun k => ?_
  rw [map_zero]
  induction k using Nat.strong_induction_on generalizing f with
  | _ k ih =>
    rw [PowerSeries.eq_X_mul_shift_add_const f, add, var, const, add_zero,
      PowerSeries.coeff_X_pow_mul']
    split
    · exact ih _ (by omega) _
    · rfl

/-- Replace the variable of a power series with coefficients in `A⟦X⟧` by `X ^ 2`. -/
def squareSum (F : PowerSeries (PowerSeries A)) : PowerSeries A :=
  .mk fun k => ∑ i ∈ Finset.range (k + 1), coeff k (X ^ (2 * i) * coeff i F)

theorem coeff_squareSum {k N : ℕ} (hN : k < N) (F : PowerSeries (PowerSeries A)) :
    coeff k (squareSum F) = ∑ i ∈ Finset.range N, coeff k (X ^ (2 * i) * coeff i F) := by
  rw [squareSum, PowerSeries.coeff_mk]
  refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_
  · simp only [Finset.mem_range] at hi ⊢
    omega
  · rw [Finset.mem_range] at hi
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

theorem squareSum_add (F G : PowerSeries (PowerSeries A)) :
    squareSum (F + G) = squareSum F + squareSum G := by
  ext k
  simp only [squareSum, PowerSeries.coeff_mk, map_add, mul_add, Finset.sum_add_distrib]

theorem squareSum_X_mul (F : PowerSeries (PowerSeries A)) :
    squareSum (X * F) = X ^ 2 * squareSum F := by
  ext k
  have H (i : ℕ) : coeff k (X ^ (2 * (i + 1)) * coeff i F) =
      if 2 ≤ k then coeff (k - 2) (X ^ (2 * i) * coeff i F) else 0 := by
    rw [show 2 * (i + 1) = 2 + 2 * i by ring, pow_add, mul_assoc, PowerSeries.coeff_X_pow_mul']
  rw [coeff_squareSum (N := k + 2) (by omega), Finset.sum_range_succ',
    PowerSeries.coeff_X_pow_mul' (squareSum F)]
  simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, mul_zero, map_zero,
    add_zero, H]
  split
  · rw [coeff_squareSum (N := k + 1) (by omega)]
  · exact Finset.sum_const_zero

theorem squareSum_C_mul (f : PowerSeries A) (F : PowerSeries (PowerSeries A)) :
    squareSum (PowerSeries.C f * F) = f * squareSum F := by
  ext k
  have h : coeff k (f * squareSum F) =
      coeff k (f * ∑ i ∈ Finset.range (k + 1), X ^ (2 * i) * coeff i F) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp := Finset.mem_antidiagonal.mp hp
    rw [coeff_squareSum (N := k + 1) (by omega), map_sum]
  rw [h, squareSum, PowerSeries.coeff_mk, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_C_mul, ← mul_assoc, ← mul_assoc, (PowerSeries.commute_X_pow f _).eq]

theorem squareSum_C (f : PowerSeries A) : squareSum (PowerSeries.C f) = f := by
  ext k
  rw [squareSum, PowerSeries.coeff_mk, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [PowerSeries.coeff_C, hi]
  · simp

theorem squareSum_mul (F G : PowerSeries (PowerSeries A)) :
    squareSum (F * G) = squareSum F * squareSum G := by
  refine sub_eq_zero.mp (series_eq_zero
    (E := fun F => squareSum (F * G) - squareSum F * squareSum G) 1
    (fun F F' => ?_) (fun F => ?_) (fun f => ?_) F)
  · simp only [add_mul, squareSum_add]
    abel
  · simp only [mul_assoc, squareSum_X_mul, mul_sub]
  · simp only [squareSum_C_mul, squareSum_C, sub_self]

/-- The homomorphism which replaces the variable of the power series with coefficients in `A⟦X⟧` by
`X ^ 2`. -/
def squareVar (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] :
    PowerSeries (PowerSeries A) →ₐ[R] PowerSeries A where
  toFun := squareSum
  map_one' := by rw [← map_one PowerSeries.C, squareSum_C]
  map_mul' := squareSum_mul
  map_zero' := by rw [← map_zero PowerSeries.C, squareSum_C]
  map_add' := squareSum_add
  commutes' c := by rw [PowerSeries.algebraMap_apply, squareSum_C]

theorem coeff_squareVar (F : PowerSeries (PowerSeries A)) (k : ℕ) : coeff k (squareVar R F) =
    ∑ i ∈ Finset.range (k + 1), if 2 * i ≤ k then coeff (k - 2 * i) (coeff i F) else 0 := by
  change coeff k (squareSum F) = _
  rw [squareSum, PowerSeries.coeff_mk]
  simp only [PowerSeries.coeff_X_pow_mul']

theorem squareVar_X_mul (F : PowerSeries (PowerSeries A)) :
    squareVar R (X * F) = X ^ 2 * squareVar R F := squareSum_X_mul F

end One

/-! ## Two variables -/

/-- The power series in two variables `h` and `s` with coefficients in `A`. -/
abbrev DoubleSeries (A : Type*) [Semiring A] := PowerSeries (PowerSeries A)

namespace DoubleSeries

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- The coefficient of `h ^ k * s ^ r`. -/
def term (k r : ℕ) : DoubleSeries A →+ A :=
  (coeff (R := A) r).toAddMonoidHom.comp (coeff (R := PowerSeries A) k).toAddMonoidHom

theorem term_apply (k r : ℕ) (f : DoubleSeries A) : term k r f = coeff r (coeff k f) := rfl

theorem ext_term {f g : DoubleSeries A} (H : ∀ k r, term k r f = term k r g) : f = g :=
  PowerSeries.ext fun k => PowerSeries.ext fun r => H k r

/-- The series with given coefficients. -/
def ofTerms (a : ℕ → ℕ → A) : DoubleSeries A := .mk fun k => .mk fun r => a k r

@[simp] theorem term_ofTerms (a : ℕ → ℕ → A) (k r : ℕ) : term k r (ofTerms a) = a k r := by
  rw [term_apply, ofTerms, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

@[simp] theorem term_smul (c : R) (k r : ℕ) (f : DoubleSeries A) :
    term k r (c • f) = c • term k r f := by
  rw [term_apply, PowerSeries.coeff_smul, PowerSeries.coeff_smul]
  rfl

theorem term_mul (k r : ℕ) (f g : DoubleSeries A) : term k r (f * g) =
    ∑ p ∈ Finset.antidiagonal k, ∑ q ∈ Finset.antidiagonal r,
      term p.1 q.1 f * term p.2 q.2 g := by
  rw [term_apply, PowerSeries.coeff_mul, map_sum]
  exact Finset.sum_congr rfl fun p _ => PowerSeries.coeff_mul _ _ _

/-- A constant series. -/
def const : A →+* DoubleSeries A := PowerSeries.C.comp PowerSeries.C

theorem term_const (k r : ℕ) (a : A) : term k r (const a) = if k = 0 ∧ r = 0 then a else 0 := by
  rw [term_apply]
  change coeff r (coeff k (PowerSeries.C (PowerSeries.C a))) = _
  rw [PowerSeries.coeff_C]
  by_cases hk : k = 0 <;> simp [hk, PowerSeries.coeff_C]

theorem term_const_mul (k r : ℕ) (a : A) (f : DoubleSeries A) :
    term k r (const a * f) = a * term k r f := by
  rw [term_apply]
  change coeff r (coeff k (PowerSeries.C (PowerSeries.C a) * f)) = _
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rfl

theorem algebraMap_const (c : R) :
    algebraMap R (DoubleSeries A) c = const (algebraMap R A c) := by
  rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]
  rfl

/-- The first variable. -/
def h : DoubleSeries A := X

/-- The second variable. -/
def s : DoubleSeries A := PowerSeries.C X

@[simp] theorem term_h_mul_zero (r : ℕ) (f : DoubleSeries A) : term 0 r (h * f) = 0 := by
  rw [term_apply, h, PowerSeries.coeff_zero_X_mul, map_zero]

@[simp] theorem term_h_mul (k r : ℕ) (f : DoubleSeries A) :
    term (k + 1) r (h * f) = term k r f := by
  rw [term_apply, h, PowerSeries.coeff_succ_X_mul]
  rfl

@[simp] theorem term_s_mul_zero (k : ℕ) (f : DoubleSeries A) : term k 0 (s * f) = 0 := by
  rw [term_apply, s, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]

@[simp] theorem term_s_mul (k r : ℕ) (f : DoubleSeries A) :
    term k (r + 1) (s * f) = term k r f := by
  rw [term_apply, s, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  rfl

theorem mul_h (f : DoubleSeries A) : f * h = h * f := (PowerSeries.commute_X f).eq

theorem mul_s (f : DoubleSeries A) : f * s = s * f := by
  refine PowerSeries.ext fun k => ?_
  rw [s, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, (PowerSeries.commute_X _).eq]

theorem mul_h_mul (f g : DoubleSeries A) : f * (h * g) = h * (f * g) := by
  rw [← mul_assoc, mul_h, mul_assoc]

theorem mul_s_mul (f g : DoubleSeries A) : f * (s * g) = s * (f * g) := by
  rw [← mul_assoc, mul_s, mul_assoc]

/-- Multiplication by `h * s ^ 2` commutes with multiplication on the right. -/
theorem shift_mul (f g : DoubleSeries A) : h * (s * (s * (f * g))) = h * (s * (s * f)) * g := by
  simp only [mul_assoc]

/-- Multiplication by `h * s ^ 2` commutes with multiplication on the left. -/
theorem mul_shift (f g : DoubleSeries A) : f * (h * (s * (s * g))) = h * (s * (s * (f * g))) := by
  rw [mul_h_mul, mul_s_mul f, mul_s_mul f]

theorem h_cancel {f g : DoubleSeries A} (H : h * f = h * g) : f = g := PowerSeries.X_mul_cancel H

theorem s_cancel {f g : DoubleSeries A} (H : s * f = s * g) : f = g := by
  refine ext_term fun k r => ?_
  rw [← term_s_mul k r f, H, term_s_mul]

/-- An additive map is zero if it is zero on the constants and commutes with the two variables. -/
theorem doubleSeries_eq_zero {E : DoubleSeries A → DoubleSeries B}
    (add : ∀ f g, E (f + g) = E f + E g) (var_h : ∀ f, E (h * f) = h * E f)
    (var_s : ∀ f, E (s * f) = s * E f) (hc : ∀ a, E (const a) = 0) (f : DoubleSeries A) :
    E f = 0 := by
  refine series_eq_zero 0 add (fun f => by rw [zero_add, pow_one]; exact var_h f) (fun f => ?_) f
  refine PowerSeries.ext fun k => ?_
  rw [map_zero]
  refine series_eq_zero (E := fun f => coeff k (E (PowerSeries.C f))) 0 (fun f g => ?_)
    (fun f => ?_) (fun a => ?_) f
  · simp only [map_add, add]
  · have H := congrArg (coeff k) (var_s (PowerSeries.C f))
    rw [s, ← map_mul, s, PowerSeries.coeff_C_mul] at H
    rw [zero_add, pow_one]
    exact H
  · exact (congrArg (coeff k) (hc a)).trans (map_zero _)

/-- A linear map of the coefficients. -/
def coeffwise (T : A →ₗ[R] B) : DoubleSeries A →ₗ[R] DoubleSeries B := coeffMap (coeffMap T)

@[simp] theorem term_coeffwise (T : A →ₗ[R] B) (k r : ℕ) (f : DoubleSeries A) :
    term k r (coeffwise T f) = T (term k r f) := by
  rw [term_apply, coeffwise, coeff_coeffMap, coeff_coeffMap]
  rfl

theorem coeffwise_h (T : A →ₗ[R] B) (f : DoubleSeries A) :
    coeffwise T (h * f) = h * coeffwise T f := by
  refine ext_term fun k r => ?_
  cases k <;> simp

theorem coeffwise_s (T : A →ₗ[R] B) (f : DoubleSeries A) :
    coeffwise T (s * f) = s * coeffwise T f := by
  refine ext_term fun k r => ?_
  cases r <;> simp

theorem coeffwise_const (T : A →ₗ[R] B) (a : A) : coeffwise T (const a) = const (T a) := by
  refine ext_term fun k r => ?_
  rw [term_coeffwise, term_const, term_const]
  split
  · rfl
  · exact map_zero T

/-- An algebra map of the coefficients. -/
def coeffwiseHom (φ : A →ₐ[R] B) : DoubleSeries A →ₐ[R] DoubleSeries B :=
  PowerSeries.mapAlgHom (PowerSeries.mapAlgHom φ)

@[simp] theorem term_coeffwiseHom (φ : A →ₐ[R] B) (k r : ℕ) (f : DoubleSeries A) :
    term k r (coeffwiseHom φ f) = φ (term k r f) := by
  rw [term_apply, coeffwiseHom, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  exact PowerSeries.coeff_map _ _ _

theorem coeffwiseHom_h (φ : A →ₐ[R] B) : coeffwiseHom φ h = h := by
  rw [coeffwiseHom, PowerSeries.mapAlgHom_apply]
  exact PowerSeries.map_X _

theorem coeffwiseHom_s (φ : A →ₐ[R] B) : coeffwiseHom φ s = s := by
  rw [coeffwiseHom, PowerSeries.mapAlgHom_apply, s, PowerSeries.map_C]
  exact congrArg _ (PowerSeries.map_X _)

theorem coeffwiseHom_const (φ : A →ₐ[R] B) (a : A) : coeffwiseHom φ (const a) = const (φ a) := by
  refine ext_term fun k r => ?_
  rw [term_coeffwiseHom, term_const, term_const]
  split
  · rfl
  · exact map_zero φ

variable (R) in
/-- The series `a * h ^ k * s ^ r`. -/
def single (k r : ℕ) : A →ₗ[R] DoubleSeries A where
  toFun a := ofTerms fun k' r' => if k' = k ∧ r' = r then a else 0
  map_add' a b := ext_term fun k' r' => by
    rw [map_add]
    simp only [term_ofTerms]
    split
    · rfl
    · exact (add_zero 0).symm
  map_smul' c a := ext_term fun k' r' => by
    rw [term_smul]
    simp only [term_ofTerms]
    split
    · rfl
    · exact (smul_zero _).symm

theorem term_single (k r k' r' : ℕ) (a : A) :
    term k' r' (single R k r a) = if k' = k ∧ r' = r then a else 0 :=
  term_ofTerms (fun k' r' => if k' = k ∧ r' = r then a else 0) k' r'

theorem h_mul_single (k r : ℕ) (a : A) : h * single R k r a = single R (k + 1) r a := by
  refine ext_term fun k' r' => ?_
  cases k' <;> simp [term_single]

theorem s_mul_single (k r : ℕ) (a : A) : s * single R k r a = single R k (r + 1) a := by
  refine ext_term fun k' r' => ?_
  cases r' <;> simp [term_single]

theorem single_zero (a : A) : single R 0 0 a = const a :=
  ext_term fun k r => by rw [term_single, term_const]

theorem const_mul_single (k r : ℕ) (a b : A) :
    const a * single R k r b = single R k r (a * b) := by
  refine ext_term fun k' r' => ?_
  rw [term_const_mul, term_single, term_single, mul_ite, mul_zero]

theorem single_mul (k r k' r' : ℕ) (a b : A) :
    single R k r a * single R k' r' b = single R (k + k') (r + r') (a * b) := by
  induction k with
  | zero =>
    induction r with
    | zero => rw [single_zero, const_mul_single, zero_add, zero_add]
    | succ r ih => rw [← s_mul_single, mul_assoc, ih, s_mul_single, add_right_comm]
  | succ k ih => rw [← h_mul_single, mul_assoc, ih, h_mul_single, add_right_comm]

theorem coeffwise_single (T : A →ₗ[R] B) (k r : ℕ) (a : A) :
    coeffwise T (single R k r a) = single R k r (T a) := by
  refine ext_term fun k' r' => ?_
  rw [term_coeffwise, term_single, term_single]
  split
  · rfl
  · exact map_zero T

theorem coeffwiseHom_single (φ : A →ₐ[R] B) (k r : ℕ) (a : A) :
    coeffwiseHom φ (single R k r a) = single R k r (φ a) := by
  refine ext_term fun k' r' => ?_
  rw [term_coeffwiseHom, term_single, term_single]
  split
  · rfl
  · exact map_zero φ

/-- A bilinear identity for the coefficients gives one for the series: if `T (a b) = S a b + S' a b`
for the coefficients `a` of `f` and `b` of `g`, then the same holds for `f` and `g`. -/
theorem coeffwise_mul (T T₁ S T₂ : A →ₗ[R] A) (f g : DoubleSeries A)
    (H : ∀ k r k' r', T (term k r f * term k' r' g) =
      T₁ (term k r f) * term k' r' g + S (term k r f) * T₂ (term k' r' g)) :
    coeffwise T (f * g) = coeffwise T₁ f * g + coeffwise S f * coeffwise T₂ g := by
  refine ext_term fun k r => ?_
  rw [term_coeffwise, map_add, term_mul, term_mul, term_mul]
  simp only [map_sum, H, Finset.sum_add_distrib, term_coeffwise]

end DoubleSeries

end HTProof
end
