module

public import HTProof.Fields.Solutions.HomologicalBrackets

/-!
# The identities for the differential and the brackets of a homological vector field

Layer F, for statement D5 of `SPEC.md`. Let `D` be a homological vector field on the formal
space of the couplings, and let `X`, `Y`, `Z` be interactions with coefficients of the degrees `m`,
`n`, `l`, with the differential `d`, the bracket and the triple operation `T` of
`HomologicalBrackets.lean`.

* `value_direction`, `value_pair`: **the vector field at small couplings.** Let `ξ` and `ζ` be
  infinitesimal parameters of the parities `m + 1` and `n + 1`. Then the vector field is `(d X) ξ`
  at `X ξ`, and at `X ξ + Y ζ` it is `(d X) ξ + (d Y) ζ + (-1)^((m+1) n) [X, Y] ξ ζ`. For
  interactions of the degree zero, `ξ` and `ζ` are small odd parameters, and the sign is one. For
  odd `X` one can take the product `θ₁ θ₂` of two new odd parameters for `ξ`: `d X = 0` if and only
  if the vector field is zero at `X θ₁ θ₂` (`value_dual`).
* `differential_square`: `d (d X) = 0`.
* `bracket_skew`: `[X, Y] = -(-1)^(m n) [Y, X]`.
* `differential_bracket`: `d [X, Y] = [d X, Y] + (-1)^m [X, d Y]`.
* `bracket_jacobi`: `[X, [Y, Z]] = [[X, Y], Z] + (-1)^(m n) [Y, [X, Z]] + d T(X, Y, Z) + T(d X, Y,
  Z) + (-1)^m T(X, d Y, Z) + (-1)^(m+n) T(X, Y, d Z)`.
* `bracket_jacobi_closed`: if `d X = d Y = d Z = 0`, the Jacobi identity holds up to `d T(X, Y, Z)`.

These are the first identities of an `L_∞` algebra. They are the derivatives of the identity
`HomologicalField.square_zero` at the coupling zero. It follows that the bracket is a graded Lie
bracket on the cohomology of `d`. This consequence is not stated as a theorem.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.HomologicalField

open Operator Koszul TensorProduct OddExtension FormalFunction Operator.PairingData
open Quantum (Change transport)
open scoped Classical

variable {ν : Type} {H T : ℕ} {F : PairingData ν H T} {R V : Type} [Ring R] [Algebra ℂ R]
  [Ring V] [Algebra ℂ V] {P : Parameters R} {Q : Parameters V} (D : HomologicalField F P)
  {m n l : ℕ} {X Y Z : In F.odd H ⊗[ℂ] R}

/-! ### The vector field at small couplings -/

/-- **The vector field at a coupling `X ξ`** is `(d X) ξ`, for an interaction `X` of the degree `m`
and an infinitesimal parameter `ξ` of the parity `m + 1`. -/
theorem value_direction (hX : F.HasDegree P m X) (f : Change P Q) {ξ : V}
    (hξ : Q.IsInfinitesimal (m + 1) ξ) {c : F.SpaceAt Q (H+T)}
    (hc : c.val = rightMul _ ξ (f.alg.toLinearMap.lTensor _ X)) :
    (D.value f c).val = rightMul _ ξ (f.alg.toLinearMap.lTensor _ (D.differential X)) := by
  refine (eval_derivative D.function (n := 0) hX f hξ (n' := c) ?_).trans ?_
  · exact hc.trans ((zero_add _).symm.trans (congrArg (· + _)
      (map_zero (f.alg.toLinearMap.lTensor _)).symm))
  · rw [D.eval_function_zero, map_zero, zero_add]
    rfl

/-- **The vector field at a coupling `X θ₁ θ₂`** for an odd interaction `X` and two new odd
parameters `θ₁` and `θ₂`. It is zero if and only if the differential of `X` is zero. -/
theorem value_dual (hX : F.HasDegree P 1 X) {c : F.SpaceAt P.extend.extend (H+T)}
    (hc : c.val = coeffMul _ P.dual (P.dualInclusion.alg.toLinearMap.lTensor _ X)) :
    (D.value P.dualInclusion c).val = 0 ↔ D.differential X = 0 := by
  rw [D.value_direction hX P.dualInclusion (P.dual_infinitesimal even_two)
    (hc.trans (rightMul_even P.dual_even _).symm), rightMul_even P.dual_even]
  exact ⟨fun h => P.dual_cancel h, fun h => by rw [h, map_zero, map_zero]⟩

/-- **The vector field at a coupling `X ξ + Y ζ`** is `(d X) ξ + (d Y) ζ + (-1)^((m+1) n) [X, Y] ξ
ζ`, for interactions `X` and `Y` of the degrees `m` and `n` and infinitesimal parameters `ξ` and `ζ`
of the parities `m + 1` and `n + 1`. -/
theorem value_pair (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y) (f : Change P Q) {ξ ζ : V}
    (hξ : Q.IsInfinitesimal (m + 1) ξ) (hζ : Q.IsInfinitesimal (n + 1) ζ) {c : F.SpaceAt Q (H+T)}
    (hc : c.val = rightMul _ ξ (f.alg.toLinearMap.lTensor _ X) +
      rightMul _ ζ (f.alg.toLinearMap.lTensor _ Y)) :
    (D.value f c).val = rightMul _ ξ (f.alg.toLinearMap.lTensor _ (D.differential X)) +
      rightMul _ ζ (f.alg.toLinearMap.lTensor _ (D.differential Y)) + (-1 : ℂ) ^ ((m + 1) * n) •
        rightMul _ (ξ * ζ) (f.alg.toLinearMap.lTensor _ (D.bracket X Y)) := by
  refine (eval_two D.function (n := 0) hX hY f hξ hζ (n' := c) ?_).trans ?_
  · rw [hc, add_assoc]
    exact (zero_add _).symm.trans (congrArg (· + _) (map_zero (f.alg.toLinearMap.lTensor _)).symm)
  · rw [D.eval_function_zero, map_zero, zero_add, D.bracket_eq hX hY, map_smul, map_smul, smul_smul,
      negOne_sq, one_smul]
    rfl

/-! ### The degrees -/

/-- **The degree of the differential.** -/
theorem differential_degree (hX : F.HasDegree P m X) : F.HasDegree P (m + 1) (D.differential X) :=
  homogeneous.congr ((D.function_parity.derivative hX).eval 0) (neg_one_pow_congr (by
    rw [Nat.even_iff, Nat.even_iff]; omega))

/-- **The degree of the bracket.** -/
theorem bracket_degree (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y) :
    F.HasDegree P (m + n) (D.bracket X Y) := by
  rw [D.bracket_eq hX hY]
  exact (homogeneous.congr (((D.function_parity.derivative hY).derivative hX).eval 0)
    (neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega))).smul _

/-- The degree of the triple operation. -/
theorem triple_degree (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y) (hZ : F.HasDegree P l Z) :
    F.HasDegree P (m + n + l + 1) (D.triple X Y Z) := by
  rw [D.triple_eq hX hY hZ]
  have h1 := (((D.function_parity.derivative hZ).derivative hY).derivative hX).eval 0
  exact (homogeneous.congr h1
    (neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega))).smul _

/-! ### The identities -/

/-- The value of the derivative along the vector field at the coupling zero. -/
theorem eval_derivativeAlong_zero (U : FormalFunction F P (In F.odd H)) :
    eval 0 (derivativeAlong D.function U) = 0 := by
  rw [eval_derivativeAlong, D.eval_function_zero, map_zero, LinearMap.zero_apply, map_zero]

/-- The derivative of the identity `D·D = 0` in the direction `X`. -/
theorem derivative_square (hX : F.HasDegree P m X) :
    derivativeAlong (derivative X D.function) D.function +
      (-1 : ℂ) ^ (m + 1) • derivativeAlong D.function (derivative X D.function) = 0 := by
  have h := derivative_leibniz D.function hX D.function_parity
  rwa [D.square_zero, map_zero, mul_one, eq_comm] at h

/-- **The differential squares to zero.** -/
theorem differential_square (X : In F.odd H ⊗[ℂ] R) : D.differential (D.differential X) = 0 := by
  refine LinearMap.congr_fun (degree_ext (F := F) (P := P)
    (A := D.differential ∘ₗ D.differential) (B := 0) fun m X hX => ?_) X
  have h := congrArg (eval 0) (D.derivative_square hX)
  rwa [map_add, map_smul, D.eval_derivativeAlong_zero, smul_zero, add_zero, map_zero,
    eval_derivativeAlong] at h

/-- **The bracket is graded antisymmetric**: `[X, Y] = -(-1)^(m n) [Y, X]`. -/
theorem bracket_skew (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y) :
    D.bracket X Y = (-(-1 : ℂ) ^ (m * n)) • D.bracket Y X := by
  rw [D.bracket_eq hX hY, D.bracket_eq hY hX, eval_derivative_comm D.function 0 hX hY, smul_smul,
    smul_smul]
  refine congrArg (· • _) ?_
  rcases neg_one_pow_eq_or ℂ m with hm | hm <;> rcases neg_one_pow_eq_or ℂ n with hn | hn <;>
    simp [pow_add, pow_mul, mul_add, hm, hn]

/-- The second derivative of the identity `D·D = 0` in the directions `X` and `Y`. -/
theorem derivative_derivative_square (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y) :
    derivativeAlong (derivative X (derivative Y D.function)) D.function +
      (-1 : ℂ) ^ ((m + 1) * n) •
        derivativeAlong (derivative Y D.function) (derivative X D.function) +
      (-1 : ℂ) ^ (n + 1) • (derivativeAlong (derivative X D.function) (derivative Y D.function) +
        (-1 : ℂ) ^ (m + 1) • derivativeAlong D.function
          (derivative X (derivative Y D.function))) = 0 := by
  have h := congrArg (derivative X) (D.derivative_square hY)
  have hV : HasParity (H+T+n) (derivative Y D.function) := (D.function_parity.derivative hY).congr
    (neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega))
  rwa [map_zero, map_add, map_smul, derivative_leibniz _ hX hV,
    derivative_leibniz _ hX D.function_parity, mul_one] at h

/-- The signs in `differential_bracket`. -/
theorem derivation_signs {M : Type*} [AddCommGroup M] [Module ℂ M] {A B C : M} (m n : ℕ)
    (h : A + (-1 : ℂ) ^ ((m + 1) * n) • B + (-1 : ℂ) ^ (n + 1) • C = 0) :
    (-1 : ℂ) ^ ((m + 1) * n) • A = (-1 : ℂ) ^ ((m + 1 + 1) * n) • C +
      (-1 : ℂ) ^ m • (-(-1 : ℂ) ^ (m * (n + 1))) • (-1 : ℂ) ^ ((n + 1 + 1) * m) • B := by
  rcases neg_one_pow_eq_or ℂ m with hm | hm <;> rcases neg_one_pow_eq_or ℂ n with hn | hn <;>
    simp only [pow_add, pow_mul, mul_add, hm, hn, pow_one, one_pow, mul_one, neg_neg,
      mul_neg] at h ⊢ <;>
    first
      | linear_combination (norm := module) h
      | linear_combination (norm := module) (-1 : ℂ) • h

/-- **The differential is a derivation of the bracket**: `d [X, Y] = [d X, Y] + (-1)^m [X, d Y]`. -/
theorem differential_bracket (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y) :
    D.differential (D.bracket X Y) =
      D.bracket (D.differential X) Y + (-1 : ℂ) ^ m • D.bracket X (D.differential Y) := by
  have h := congrArg (eval 0) (D.derivative_derivative_square hX hY)
  simp only [map_add, map_smul, D.eval_derivativeAlong_zero, smul_zero, add_zero, map_zero,
    eval_derivativeAlong] at h
  have hdX := D.differential_degree hX
  have hdY := D.differential_degree hY
  rw [D.bracket_skew hX hdY, D.bracket_eq hX hY, D.bracket_eq hdX hY, D.bracket_eq hdY hX, map_smul]
  exact derivation_signs m n h

/-- The third derivative of the identity `D·D = 0` in the directions `X`, `Y` and `Z`, at the
coupling zero. -/
theorem eval_third_square (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y)
    (hZ : F.HasDegree P l Z) :
    D.differential (D.thirdDerivative X Y Z) + (-1 : ℂ) ^ ((m + 1) * (n + l + 1)) •
        D.secondDerivative (D.secondDerivative Y Z) X +
      (-1 : ℂ) ^ ((n + 1) * l) • (D.secondDerivative (D.secondDerivative X Z) Y +
        (-1 : ℂ) ^ ((m + 1) * l) • D.thirdDerivative (D.differential Z) X Y) +
      (-1 : ℂ) ^ (l + 1) • (D.secondDerivative (D.secondDerivative X Y) Z +
        (-1 : ℂ) ^ ((m + 1) * n) • D.thirdDerivative (D.differential Y) X Z +
        (-1 : ℂ) ^ (n + 1) • D.thirdDerivative (D.differential X) Y Z) = 0 := by
  have h := congrArg (derivative X) (D.derivative_derivative_square hY hZ)
  have hV := D.function_parity
  have hV1 : HasParity (H+T+l) (derivative Z D.function) := (hV.derivative hZ).congr
    (neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega))
  have hV2 : HasParity (H+T+n) (derivative Y D.function) := (hV.derivative hY).congr
    (neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega))
  have hV3 : HasParity (H+T+(n+l+1)) (derivative Y (derivative Z D.function)) :=
    ((hV.derivative hZ).derivative hY).congr
      (neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega))
  simp only [map_zero, map_add, map_smul] at h
  rw [derivative_leibniz _ hX hV3, derivative_leibniz _ hX hV1, derivative_leibniz _ hX hV2,
    derivative_leibniz _ hX hV] at h
  have h1 := congrArg (eval 0) h
  simp only [map_zero, map_add, map_smul, D.eval_derivativeAlong_zero, smul_zero, add_zero,
    eval_derivativeAlong] at h1
  rw [← h1]
  simp only [smul_add]
  rfl

/-- The signs in `bracket_jacobi`. -/
theorem jacobi_homotopy_signs {M : Type*} [AddCommGroup M] [Module ℂ M]
    {A B₁ B₂ B₃ C₁ C₂ C₃ : M} (m n l : ℕ)
    (h : A + (-1 : ℂ) ^ ((m + 1) * (n + l + 1)) • B₁ + (-1 : ℂ) ^ ((n + 1) * l) •
        (B₂ + (-1 : ℂ) ^ ((m + 1) * l) • C₁) + (-1 : ℂ) ^ (l + 1) •
          (B₃ + (-1 : ℂ) ^ ((m + 1) * n) • C₂ + (-1 : ℂ) ^ (n + 1) • C₃) = 0) :
    (-(-1 : ℂ) ^ (m * (n + l))) • (-1 : ℂ) ^ ((n + 1) * l) • (-1 : ℂ) ^ ((n + l + 1) * m) • B₁ =
      (-1 : ℂ) ^ ((m + 1) * n) • (-1 : ℂ) ^ ((m + n + 1) * l) • B₃ +
        (-1 : ℂ) ^ (m * n) • (-(-1 : ℂ) ^ (n * (m + l))) • (-1 : ℂ) ^ ((m + 1) * l) •
          (-1 : ℂ) ^ ((m + l + 1) * n) • B₂ +
        ((-(-1 : ℂ) ^ (m * n + m * l + n * l + n)) • A +
          (-(-1 : ℂ) ^ ((m + 1) * n + (m + 1) * l + n * l + n)) • C₃ +
          (-1 : ℂ) ^ m • (-(-1 : ℂ) ^ (m * (n + 1) + m * l + (n + 1) * l + (n + 1))) •
            (-1 : ℂ) ^ ((m + 1) * (n + 1 + 1)) • C₂ +
          (-1 : ℂ) ^ (m + n) • (-(-1 : ℂ) ^ (m * n + m * (l + 1) + n * (l + 1) + n)) •
            (-1 : ℂ) ^ ((n + 1) * (l + 1 + 1)) • (-1 : ℂ) ^ ((m + 1) * (l + 1 + 1)) • C₁) := by
  rcases neg_one_pow_eq_or ℂ m with hm | hm <;> rcases neg_one_pow_eq_or ℂ n with hn | hn <;>
    rcases neg_one_pow_eq_or ℂ l with hl | hl <;>
    simp only [pow_add, pow_mul, mul_add, hm, hn, hl, pow_one, one_pow, mul_one, neg_neg,
      mul_neg] at h ⊢ <;>
    first
      | linear_combination (norm := module) h
      | linear_combination (norm := module) (-1 : ℂ) • h

/-- **The Jacobi identity up to homotopy**: `[X, [Y, Z]] = [[X, Y], Z] + (-1)^(m n) [Y, [X, Z]] +
d T(X, Y, Z) + T(d X, Y, Z) + (-1)^m T(X, d Y, Z) + (-1)^(m+n) T(X, Y, d Z)`. -/
theorem bracket_jacobi (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y) (hZ : F.HasDegree P l Z) :
    D.bracket X (D.bracket Y Z) = D.bracket (D.bracket X Y) Z +
      (-1 : ℂ) ^ (m * n) • D.bracket Y (D.bracket X Z) +
        (D.differential (D.triple X Y Z) + D.triple (D.differential X) Y Z +
          (-1 : ℂ) ^ m • D.triple X (D.differential Y) Z +
            (-1 : ℂ) ^ (m + n) • D.triple X Y (D.differential Z)) := by
  have h := D.eval_third_square hX hY hZ
  have hdX := D.differential_degree hX
  have hdY := D.differential_degree hY
  have hdZ := D.differential_degree hZ
  -- the brackets with a bracket
  have key {a b c : ℕ} {A B C : In F.odd H ⊗[ℂ] R} (hA : F.HasDegree P a A)
      (hB : F.HasDegree P b B) (hC : F.HasDegree P c C) : D.bracket (D.bracket A B) C =
        (-1 : ℂ) ^ ((a + 1) * b) • (-1 : ℂ) ^ ((a + b + 1) * c) •
          D.secondDerivative (D.secondDerivative A B) C := by
    rw [D.bracket_eq (D.bracket_degree hA hB) hC, D.bracket_eq hA hB, map_smul,
      LinearMap.smul_apply, map_smul, smul_comm]
    rfl
  -- the triple operations with a differential
  have h2 : D.triple X (D.differential Y) Z =
      (-(-1 : ℂ) ^ (m * (n + 1) + m * l + (n + 1) * l + (n + 1))) •
        (-1 : ℂ) ^ ((m + 1) * (n + 1 + 1)) • D.thirdDerivative (D.differential Y) X Z := by
    rw [D.triple_eq hX hdY hZ, derivative_comm _ hX hdY, map_smul]
    rfl
  have h3 : D.triple X Y (D.differential Z) =
      (-(-1 : ℂ) ^ (m * n + m * (l + 1) + n * (l + 1) + n)) • (-1 : ℂ) ^ ((n + 1) * (l + 1 + 1)) •
        (-1 : ℂ) ^ ((m + 1) * (l + 1 + 1)) • D.thirdDerivative (D.differential Z) X Y := by
    rw [D.triple_eq hX hY hdZ, derivative_comm _ hY hdZ, map_smul, derivative_comm _ hX hdZ,
      map_smul, map_smul]
    rfl
  rw [D.bracket_skew hX (D.bracket_degree hY hZ), D.bracket_skew hY (D.bracket_degree hX hZ),
    key hY hZ hX, key hX hY hZ, key hX hZ hY, h2, h3, D.triple_eq hX hY hZ, D.triple_eq hdX hY hZ,
    map_smul]
  exact jacobi_homotopy_signs m n l h

/-- **The Jacobi identity for closed interactions** holds up to the differential of the triple
operation. -/
theorem bracket_jacobi_closed (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y)
    (hZ : F.HasDegree P l Z) (dX : D.differential X = 0) (dY : D.differential Y = 0)
    (dZ : D.differential Z = 0) :
    D.bracket X (D.bracket Y Z) = D.bracket (D.bracket X Y) Z +
      (-1 : ℂ) ^ (m * n) • D.bracket Y (D.bracket X Z) + D.differential (D.triple X Y Z) := by
  rw [D.bracket_jacobi hX hY hZ, dX, dY, dZ]
  simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]

end HTProof.Pairing.HomologicalField
end
