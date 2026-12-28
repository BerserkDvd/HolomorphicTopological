module

public import HTProof.Fields.Solutions.HomologicalIdentities

/-!
# Parameters for the operations of a homological vector field

Layer F, for statement D5 of `SPEC.md`. Let `D` be a homological vector field on the formal space
of the couplings, with the differential, the bracket and the triple operation of
`HomologicalBrackets.lean`. Let `X` and `Y` be interactions with coefficients of the degrees `m` and
`n`.

* **Parameters.** The operations commute with the multiplication of the last interaction by any
  parameter from the right (`differential_rightMul`, `bracket_rightMul`, `triple_rightMul`). If a
  parameter `r` of the parity `a` is multiplied to `X`, there is a sign: `[X r, Y] = (-1)^(a n) [X,
  Y] r` (`bracket_rightMul_left`). So the bracket is bilinear over the even parameters
  (`bracket_coeffMul`, `bracket_coeffMul_left`).
* **Changes of the parameters.** The operations commute with changes of the parameters
  (`differential_over`, `bracket_over`, `triple_over`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.HomologicalField

open Operator Koszul TensorProduct OddExtension FormalFunction Operator.PairingData
open Quantum (Change transport)
open scoped Classical

variable {ν : Type} {H T : ℕ} {F : PairingData ν H T} {R V : Type} [Ring R] [Algebra ℂ R]
  [Ring V] [Algebra ℂ V] {P : Parameters R} {Q : Parameters V} (D : HomologicalField F P)
  {m n l a : ℕ} {X Y Z : In F.odd H ⊗[ℂ] R}

/-! ### Multiplication by parameters -/

/-- The degree of the product with a parameter of the parity `a`. -/
theorem degree_rightMul (hX : F.HasDegree P m X) {r : R} (hr : P.parity r = (-1 : ℂ) ^ a • r) :
    F.HasDegree P (m + a) (rightMul _ r X) :=
  homogeneous.congr (homogeneous.rightMul hX hr) (neg_one_pow_congr (by
    rw [Nat.even_iff, Nat.even_iff]; omega))

/-- To prove a statement on the multiplication by a parameter from the right, it is enough to
consider the parameters which are even or odd. -/
theorem rightMul_ext {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {A B : M ⊗[ℂ] R →ₗ[ℂ] W ⊗[ℂ] R} (h : ∀ (a : ℕ) (r : R), P.parity r = (-1 : ℂ) ^ a • r →
      ∀ X, A (rightMul M r X) = rightMul W r (B X)) (r : R) (X : M ⊗[ℂ] R) :
    A (rightMul M r X) = rightMul W r (B X) := by
  have h1 (a : ℕ) := h a _ (signPart_sign (σ := P.parity.toLinearMap) (d := a) P.invol r) X
  rw [← signPart_add (σ := P.parity.toLinearMap) (d := 0) r, rightMul_add_param,
    rightMul_add_param, map_add, h1, h1]

/-- **The differential commutes with the multiplication by parameters from the right.** -/
theorem differential_rightMul (r : R) (X : In F.odd H ⊗[ℂ] R) :
    D.differential (rightMul _ r X) = rightMul _ r (D.differential X) := by
  rw [differential_eq, derivative_rightMul]
  rfl

/-- **The bracket commutes with the multiplication of the second interaction by parameters from the
right.** -/
theorem bracket_rightMul (r : R) (X Y : In F.odd H ⊗[ℂ] R) :
    D.bracket X (rightMul _ r Y) = rightMul _ r (D.bracket X Y) := by
  refine rightMul_ext (P := P) (A := D.bracket X) (B := D.bracket X) (fun a r hr Y => ?_) r Y
  refine LinearMap.congr_fun (degree_ext (F := F) (P := P) (A := D.bracket.flip (rightMul _ r Y))
    (B := rightMul _ r ∘ₗ D.bracket.flip Y) fun m X hX => ?_) X
  refine LinearMap.congr_fun (degree_ext (F := F) (P := P) (A := D.bracket X ∘ₗ rightMul _ r)
    (B := rightMul _ r ∘ₗ D.bracket X) fun n Y hY => ?_) Y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, D.bracket_eq hX (degree_rightMul hY hr),
    D.bracket_eq hX hY, derivative_rightMul, derivative_mulRight _ hX hr, map_smul, eval_mulRight,
    map_smul, smul_smul]
  refine congrArg (· • _) ?_
  rw [mul_add, pow_add, mul_assoc, negOne_sq, mul_one]

/-- The triple operation commutes with the multiplication of the last interaction by parameters from
the right. -/
theorem triple_rightMul (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y) (r : R)
    (Z : In F.odd H ⊗[ℂ] R) :
    D.triple X Y (rightMul _ r Z) = rightMul _ r (D.triple X Y Z) := by
  refine rightMul_ext (P := P) (A := D.triple X Y) (B := D.triple X Y) (fun a r hr Z => ?_) r Z
  refine LinearMap.congr_fun (degree_ext (F := F) (P := P) (A := D.triple X Y ∘ₗ rightMul _ r)
    (B := rightMul _ r ∘ₗ D.triple X Y) fun l Z hZ => ?_) Z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, D.triple_eq hX hY (degree_rightMul hZ hr),
    D.triple_eq hX hY hZ, derivative_rightMul, derivative_mulRight _ hY hr, map_smul,
    derivative_mulRight _ hX hr, map_smul, map_smul, eval_mulRight, map_smul, smul_smul, smul_smul]
  refine congrArg (· • _) ?_
  rcases neg_one_pow_eq_or ℂ m with hm | hm <;> rcases neg_one_pow_eq_or ℂ n with hn | hn <;>
    rcases neg_one_pow_eq_or ℂ a with ha | ha <;>
    simp [pow_add, pow_mul, mul_add, hm, hn, ha]

/-- **A parameter which is multiplied to the first interaction**: `[X r, Y] = (-1)^(a n) [X, Y] r`,
for a parameter `r` of the parity `a` and an interaction `Y` of the degree `n`. -/
theorem bracket_rightMul_left (hY : F.HasDegree P n Y) {r : R}
    (hr : P.parity r = (-1 : ℂ) ^ a • r) (X : In F.odd H ⊗[ℂ] R) :
    D.bracket (rightMul _ r X) Y = (-1 : ℂ) ^ (a * n) • rightMul _ r (D.bracket X Y) := by
  refine LinearMap.congr_fun (degree_ext (F := F) (P := P) (A := D.bracket.flip Y ∘ₗ rightMul _ r)
    (B := (-1 : ℂ) ^ (a * n) • rightMul _ r ∘ₗ D.bracket.flip Y) fun m X hX => ?_) X
  rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, D.bracket_eq (degree_rightMul hX hr) hY, D.bracket_eq hX hY,
    derivative_rightMul, eval_mulRight, map_smul, smul_smul, ← pow_add]
  exact congrArg (fun k => (-1 : ℂ) ^ k • _) (by ring)

/-- The differential is linear over the even parameters. -/
theorem differential_coeffMul {q : R} (hq : P.parity q = q) (X : In F.odd H ⊗[ℂ] R) :
    D.differential (coeffMul _ q X) = coeffMul _ q (D.differential X) := by
  rw [← rightMul_even hq, ← rightMul_even hq, differential_rightMul]

/-- **The bracket is linear over the even parameters** in the second interaction. -/
theorem bracket_coeffMul {q : R} (hq : P.parity q = q) (X Y : In F.odd H ⊗[ℂ] R) :
    D.bracket X (coeffMul _ q Y) = coeffMul _ q (D.bracket X Y) := by
  rw [← rightMul_even hq, ← rightMul_even hq, bracket_rightMul]

/-- The bracket is linear over the even parameters in the first interaction. -/
theorem bracket_coeffMul_left {q : R} (hq : P.parity q = q) (X Y : In F.odd H ⊗[ℂ] R) :
    D.bracket (coeffMul _ q X) Y = coeffMul _ q (D.bracket X Y) := by
  refine LinearMap.congr_fun (degree_ext (F := F) (P := P) (A := D.bracket (coeffMul _ q X))
    (B := coeffMul _ q ∘ₗ D.bracket X) fun n Y hY => ?_) Y
  have h := D.bracket_rightMul_left hY (a := 0) (r := q) (by rw [hq, pow_zero, one_smul]) X
  rwa [rightMul_even hq, rightMul_even hq, zero_mul, pow_zero, one_smul] at h

/-! ### Changes of the parameters -/

/-- The coupling zero after a change of the parameters. -/
theorem eval_zero_over (f : Change P Q) {N : Type} [AddCommGroup N] [Module ℂ N]
    (Φ : FormalFunction F P N) :
    eval 0 (FormalFunction.over f Φ) = f.alg.toLinearMap.lTensor N (eval 0 Φ) := by
  have h : transport F f 0 = 0 := Subtype.ext (map_zero (f.alg.toLinearMap.lTensor _))
  rw [← eval_over, h]

/-- **The differential commutes with changes of the parameters.** -/
theorem differential_over (f : Change P Q) (X : In F.odd H ⊗[ℂ] R) :
    (D.over f).differential (f.alg.toLinearMap.lTensor _ X) =
      f.alg.toLinearMap.lTensor _ (D.differential X) := by
  rw [differential_eq, differential_eq, ← eval_zero_over, derivative_over, function_over]

/-- **The bracket commutes with changes of the parameters.** -/
theorem bracket_over (f : Change P Q) (X Y : In F.odd H ⊗[ℂ] R) :
    (D.over f).bracket (f.alg.toLinearMap.lTensor _ X) (f.alg.toLinearMap.lTensor _ Y) =
      f.alg.toLinearMap.lTensor _ (D.bracket X Y) := by
  let g := f.alg.toLinearMap.lTensor (In F.odd H)
  refine LinearMap.congr_fun (degree_ext (F := F) (P := P)
    (A := (D.over f).bracket.flip (g Y) ∘ₗ g) (B := g ∘ₗ D.bracket.flip Y) fun m X hX => ?_) X
  refine LinearMap.congr_fun (degree_ext (F := F) (P := P)
    (A := (D.over f).bracket (g X) ∘ₗ g) (B := g ∘ₗ D.bracket X) fun n Y hY => ?_) Y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, bracket_eq _ (homogeneous.change hX f)
    (homogeneous.change hY f), D.bracket_eq hX hY, map_smul, ← eval_zero_over, derivative_over,
    derivative_over, function_over]

/-- The triple operation commutes with changes of the parameters. -/
theorem triple_over (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y) (hZ : F.HasDegree P l Z)
    (f : Change P Q) : (D.over f).triple (f.alg.toLinearMap.lTensor _ X)
      (f.alg.toLinearMap.lTensor _ Y) (f.alg.toLinearMap.lTensor _ Z) =
        f.alg.toLinearMap.lTensor _ (D.triple X Y Z) := by
  rw [triple_eq _ (homogeneous.change hX f) (homogeneous.change hY f) (homogeneous.change hZ f),
    D.triple_eq hX hY hZ, map_smul, ← eval_zero_over, derivative_over, derivative_over,
    derivative_over, function_over]

end HTProof.Pairing.HomologicalField
end
