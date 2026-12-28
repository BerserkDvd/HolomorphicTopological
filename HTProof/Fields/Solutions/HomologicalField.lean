module

public import HTProof.Fields.Solutions.FormalVectorFields

/-!
# Homological vector fields on the formal space of the couplings

Layer F, for statement D5 of `SPEC.md`. A homological vector field on the formal space of
the couplings of a theory `F` is an odd vector field which is zero at the coupling zero and which
squares to zero (`HomologicalField F P`). It maps a small coupling `n` with coefficients in the
parameters `Q` to an interaction of the opposite parity, for every change of the parameters from `P`
to `Q`, and it commutes with changes of the parameters. An example is the vector field at a
solution: if `δ` is a zero of the vector field `η`, then `n ↦ η(δ + n)` is a homological vector
field.

* `HomologicalField.function`: the vector field as a function on the formal space. It is linear to
  first order, and it has derivatives of all orders.
* `HomologicalField.square_zero`: **the vector field squares to zero**: its derivative along itself
  is the function zero.
* `HomologicalField.over`: the vector field with more parameters.

In the next file, `HomologicalBrackets.lean`, the derivatives at the coupling zero give the
differential and the bracket of the interactions.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Koszul TensorProduct OddExtension
open Quantum (Change transport)
open scoped Classical

/-- **A homological vector field on the formal space of the couplings** of the theory `F` over the
parameters `P`. Its values at the couplings with coefficients in the parameters `Q` are defined for
every change of the parameters from `P` to `Q`. -/
structure HomologicalField {ν : Type} {H T : ℕ} (F : PairingData ν H T) {R : Type} [Ring R]
    [Algebra ℂ R] (P : Parameters R) where
  /-- The value at a small coupling. -/
  value : ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V}, Change P Q →
    F.SpaceAt Q (H+T) → F.SpaceAt Q (H+T+1)
  /-- The values commute with changes of the parameters. -/
  natural : ∀ {V W : Type} [Ring V] [Algebra ℂ V] [Ring W] [Algebra ℂ W] {Q : Parameters V}
    {S : Parameters W} (f : Change P Q) (g : Change Q S) (n : F.SpaceAt Q (H+T)),
      g.alg.toLinearMap.lTensor _ (value f n).val =
        (value (Deformation.compose f g) (transport F g n)).val
  /-- The vector field is zero at the coupling zero. -/
  zero : value (Deformation.identity P) 0 = 0
  /-- The vector field squares to zero: the coefficient of a new odd parameter `θ` in the value at
  `n + θ η(n)`, where `η(n)` is the value at `n`, is zero. -/
  square : ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q)
    (n : F.SpaceAt Q (H+T)), (coeff Q.parity).lTensor _
      (value (Deformation.compose f (Quantum.inclusion Q))
        (F.shiftCoupling Q n (value f n))).val = 0

namespace HomologicalField

open FormalFunction

variable {ν : Type} {H T : ℕ} {F : PairingData ν H T} {R V : Type} [Ring R] [Algebra ℂ R]
  [Ring V] [Algebra ℂ V] {P : Parameters R} {Q : Parameters V} (D : HomologicalField F P)

/-- **The vector field as a function** on the formal space of the couplings. -/
def function : FormalFunction F P (In F.odd H) where
  value f n := (D.value f n).val
  natural := D.natural

/-- The values of the vector field have the total parity `H+T+1`. -/
theorem function_parity : HasParity (H+T+1) D.function :=
  ⟨fun f n => PairingData.homogeneous_of_mem (D.value f n).prop⟩

/-- The vector field is zero at the coupling zero. -/
theorem eval_function_zero : eval 0 D.function = 0 := congrArg Subtype.val D.zero

/-- Two vector fields with the same values are equal. -/
theorem ext {D D' : HomologicalField F P} (h : ∀ {V : Type} [Ring V] [Algebra ℂ V]
    {Q : Parameters V} (f : Change P Q) (n : F.SpaceAt Q (H+T)), D.value f n = D'.value f n) :
    D = D' := by
  obtain ⟨a, _⟩ := D
  obtain ⟨b, _⟩ := D'
  obtain rfl : @a = @b := by
    funext V _ _ Q f n
    exact h f n
  rfl

/-- **The vector field with more parameters.** -/
def over (f : Change P Q) : HomologicalField F Q where
  value g n := D.value (Deformation.compose f g) n
  natural g g' n := D.natural (Deformation.compose f g) g' n
  zero := by
    have h1 := D.natural (Deformation.identity P) f 0
    rw [D.zero] at h1
    have h2 : transport F f 0 = 0 := Subtype.ext (map_zero (f.alg.toLinearMap.lTensor _))
    rw [h2] at h1
    exact Subtype.ext (h1.symm.trans (map_zero (f.alg.toLinearMap.lTensor _)))
  square g n := D.square (Deformation.compose f g) n

/-- The function of the vector field with more parameters. -/
theorem function_over (f : Change P Q) :
    (D.over f).function = FormalFunction.over f D.function := rfl

/-- The derivative of the vector field at a coupling `n` in the direction of its value at `n` is
zero. -/
theorem eval_square_zero (n : F.SpaceAt P (H+T)) :
    eval n (derivative (eval n D.function) D.function) = 0 := by
  let u := D.value (Deformation.identity P) n
  let ι := Quantum.inclusion P
  -- the coupling `n + θ u` is `n + (± u) θ`
  let c : ℂ := (-1) ^ (H+T+1)
  have h1 : (F.shiftCoupling P n u).val = (transport F ι n).val +
      rightMul _ (gen P.parity) (ι.alg.toLinearMap.lTensor _ (c • u.val)) := by
    change _ + F.moveTheta P u.val = _
    rw [F.moveTheta_val, ← map_smul, mark_eq_rightMul]
    rfl
  have hu : F.homogeneous P (H+T+1) (c • u.val) :=
    (PairingData.homogeneous_of_mem u.prop).smul c
  have h2 := eval_derivative D.function hu ι (P.theta_infinitesimal odd_one) h1
  have h3 := D.square (Deformation.identity P) n
  have h4 : (coeff P.parity).lTensor _ (eval (F.shiftCoupling P n u)
      (FormalFunction.over ι D.function)) = 0 := h3
  rw [h2, map_add, ← mark_eq_rightMul, coeff_mark_tensor, map_smul, LinearMap.smul_apply,
    map_smul] at h4
  have h5 : (coeff P.parity).lTensor _ (ι.alg.toLinearMap.lTensor _ (eval n D.function)) = 0 :=
    coeff_base_tensor _
  rw [h5, zero_add] at h4
  exact (smul_eq_zero.mp h4).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- **The vector field squares to zero**: its derivative along itself is zero. -/
theorem square_zero : derivativeAlong D.function D.function = 0 := by
  refine ext_eval fun f n => ?_
  rw [derivativeAlong_over, map_zero, map_zero, eval_derivativeAlong]
  exact (D.over f).eval_square_zero n

end HomologicalField

end HTProof.Pairing
end
