module

public import HTProof.Fields.Solutions.HigherDerivatives

/-!
# Vector fields on the formal space of the couplings

Layer F, for statement D5 of `SPEC.md`. A function `U` on the formal space of the couplings
with values in the interactions is a vector field on this space. The derivative of a function `Φ`
along `U` is the function `U·Φ` with the value `(∂_(U(n)) Φ)(n)` at `n`
(`FormalFunction.derivativeAlong`).

* `HasParity`: the values of a function have a total parity. If the values of `Φ` have the total
  parity `a`, those of `∂_X Φ` have the total parity `a + k` (`HasParity.derivative`).
* `derivative_leibniz`: **the Leibniz rule.** Let `X` have the total parity `H+T+k`, and let the
  values of `U` have the total parity `H+T+b`. Then `∂_X (U·Φ) = (∂_X U)·Φ + (-1)^(k b) U·(∂_X Φ)`.
* `derivative_rightMul`, `derivative_mulRight`: the derivatives and the multiplication by a
  parameter `r` of the parity `a` from the right, `∂_(X r) Φ = (∂_X Φ) r` and
  `∂_X (Φ r) = (-1)^(k a) (∂_X Φ) r`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.FormalFunction

open Operator Koszul TensorProduct OddExtension
open Quantum (Change transport)
open scoped Classical

variable {ν ν' : Type} {H T H' T' : ℕ} {F : PairingData ν H T} {F' : PairingData ν' H' T'}
  {R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] {P : Parameters R} {Q : Parameters V}
  {N : Type} [AddCommGroup N] [Module ℂ N] {k a b : ℕ}

/-! ### Multiplication from the right -/

/-- The multiplication of a function by a parameter from the right. -/
def mulRight (r : R) : FormalFunction F P N →ₗ[ℂ] FormalFunction F P N where
  toFun Φ := ⟨fun f n => rightMul N (f.alg r) (Φ.value f n), fun f g n => by
    rw [g.rightMul_change, Φ.natural]
    rfl⟩
  map_add' _ _ := ext fun _ _ => map_add _ _ _
  map_smul' _ _ := ext fun _ _ => map_smul _ _ _

/-- The value of the product. -/
theorem eval_mulRight (r : R) (n : F.SpaceAt P (H+T)) (Φ : FormalFunction F P N) :
    eval n (mulRight r Φ) = rightMul N r (eval n Φ) := rfl

/-- The product with a parameter after a change of the parameters. -/
theorem over_mulRight (f : Change P Q) (r : R) (Φ : FormalFunction F P N) :
    over f (mulRight r Φ) = mulRight (f.alg r) (over f Φ) := rfl

variable (Φ : FormalFunction F P N) {X : In F.odd H ⊗[ℂ] R}

/-- The derivative in the direction `X r` is `(∂_X Φ) r`. -/
theorem derivative_rightMul (r : R) (X : In F.odd H ⊗[ℂ] R) :
    derivative (rightMul _ r X) Φ = mulRight r (derivative X Φ) := by
  refine ext_eval fun f n => ?_
  rw [derivative_over, over_mulRight, derivative_over, eval_mulRight, eval_derivative_slope,
    eval_derivative_slope, f.rightMul_change, slope_rightMul]

/-- **The derivative of a product with a parameter** `r` of the parity `a`:
`∂_X (Φ r) = (-1)^(k a) (∂_X Φ) r`. -/
theorem derivative_mulRight (hX : F.homogeneous P (H+T+k) X) {r : R}
    (hr : P.parity r = (-1 : ℂ) ^ a • r) :
    derivative X (mulRight r Φ) = (-1 : ℂ) ^ (k * a) • mulRight r (derivative X Φ) := by
  refine ext_eval fun f n => ?_
  rw [derivative_over, over_mulRight, map_smul, over_mulRight, derivative_over, map_smul,
    eval_mulRight, eval_derivative_slope, eval_derivative_slope]
  refine slope_unique (hX.change f) fun g ξ hξ n' hn => ?_
  rw [over_mulRight, eval_mulRight, eval_mulRight, eval_direction (over f Φ) (hX.change f) g hξ hn,
    map_add, map_smul, map_smul, g.rightMul_change, g.rightMul_change, rightMul_mul, rightMul_mul,
    Parameters.commute_sign hξ.parity (g.parity_image (f.parity_image hr)), rightMul_smul_param]

/-! ### The parity of the values -/

/-- **The values of the function have the total parity `a`.** -/
structure HasParity (a : ℕ) (U : FormalFunction F P (In F'.odd H')) : Prop where
  value : ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q)
    (n : F.SpaceAt Q (H+T)), F'.homogeneous Q a (U.value f n)

variable {U : FormalFunction F P (In F'.odd H')}

/-- The parity of the values after a change of the parameters. -/
theorem HasParity.over (h : HasParity a U) (f : Change P Q) :
    HasParity a (FormalFunction.over f U) := ⟨fun _ _ => h.value _ _⟩

/-- The parity of a value. -/
theorem HasParity.eval (h : HasParity a U) (n : F.SpaceAt P (H+T)) :
    F'.homogeneous P a (FormalFunction.eval n U) := h.value _ n

/-- Only the parity of the number `a` matters. -/
theorem HasParity.congr (h : HasParity a U) (hab : (-1 : ℂ) ^ a = (-1) ^ b) : HasParity b U :=
  ⟨fun f n => PairingData.homogeneous.congr (h.value f n) hab⟩

/-- **The parity of the derivative** in a direction of the total parity `H+T+k`. -/
theorem HasParity.derivative (h : HasParity a U) (hX : F.homogeneous P (H+T+k) X) :
    HasParity (a + k) (FormalFunction.derivative X U) := by
  refine ⟨fun {V} _ _ {Q} f n => ?_⟩
  rw [value_eq, derivative_over, eval_derivative_slope]
  refine PairingData.homogeneous_cancel k fun g ξ hξ => ?_
  obtain ⟨n', hn⟩ := exists_direction (transport F g n) ((hX.change f).change g) hξ
  have h1 := eval_direction (FormalFunction.over f U) (hX.change f) g hξ hn
  rw [← sub_eq_iff_eq_add'] at h1
  rw [← h1]
  refine PairingData.homogeneous.congr (PairingData.homogeneous.sub (((h.over f).over g).eval n')
    (((h.over f).eval n).change g)) ?_
  rw [pow_add, pow_add, mul_assoc, negOne_sq, mul_one]

/-! ### The derivative along a vector field -/

/-- **The derivative of a function along a vector field.** Its value at `n` is the derivative of `Φ`
at `n` in the direction `U(n)`. -/
def derivativeAlong : FormalFunction F P (In F.odd H) →ₗ[ℂ] FormalFunction F P N →ₗ[ℂ]
    FormalFunction F P N :=
  LinearMap.mk₂ ℂ (fun U Φ =>
    { value := fun f n => slope n (over f Φ) (U.value f n)
      natural := fun f g n => by rw [← slope_over, over_over, U.natural] })
    (fun U U' Φ => ext fun f n => map_add (slope n (over f Φ)) _ _)
    (fun c U Φ => ext fun f n => map_smul (slope n (over f Φ)) c _)
    (fun U Φ Ψ => ext fun f n => by
      have h := eval_derivative_slope (over f (Φ + Ψ)) n (U.value f n)
      rw [map_add, map_add, map_add, eval_derivative_slope, eval_derivative_slope] at h
      exact h.symm)
    (fun c U Φ => ext fun f n => by
      have h := eval_derivative_slope (over f (c • Φ)) n (U.value f n)
      rw [map_smul, map_smul, map_smul, eval_derivative_slope] at h
      exact h.symm)

/-- The value of the derivative along a vector field. -/
theorem eval_derivativeAlong (U : FormalFunction F P (In F.odd H)) (n : F.SpaceAt P (H+T)) :
    eval n (derivativeAlong U Φ) = eval n (derivative (eval n U) Φ) := by
  rw [eval_derivative_slope]
  change slope n (over (Deformation.identity P) Φ) (eval n U) = _
  rw [over_identity]

/-- The derivative along a vector field after a change of the parameters. -/
theorem derivativeAlong_over (U : FormalFunction F P (In F.odd H)) (f : Change P Q) :
    over f (derivativeAlong U Φ) = derivativeAlong (over f U) (over f Φ) := rfl

/-- The Leibniz rule for the values. -/
theorem eval_derivative_leibniz (hX : F.homogeneous P (H+T+k) X)
    {U : FormalFunction F P (In F.odd H)} (hU : HasParity (H+T+b) U) (n : F.SpaceAt P (H+T)) :
    eval n (derivative X (derivativeAlong U Φ)) = eval n (derivativeAlong (derivative X U) Φ) +
      (-1 : ℂ) ^ (k * b) • eval n (derivativeAlong U (derivative X Φ)) := by
  rw [eval_derivative_slope]
  refine slope_unique hX fun f ξ hξ n' hn => ?_
  -- the value of the vector field at `n + X ξ`
  have h1 := eval_derivative U hX f hξ hn
  rw [derivativeAlong_over, eval_derivativeAlong, h1, map_add, LinearMap.add_apply, map_add,
    derivative_rightMul, eval_mulRight, ← derivative_over, ← derivative_over,
    eval_derivative _ hX f hξ hn, eval_derivative _ hX f hξ hn, eval_derivativeAlong,
    eval_derivativeAlong, eval_derivativeAlong, eval_derivative_comm Φ n hX (hU.eval n)]
  rw [map_add (rightMul N ξ), rightMul_mul, hξ.square, rightMul_zero_param, add_zero, map_add,
    map_add, map_smul]
  abel

/-- **The Leibniz rule.** Let `X` have the total parity `H+T+k`, and let the values of the vector
field `U` have the total parity `H+T+b`. Then `∂_X (U·Φ) = (∂_X U)·Φ + (-1)^(k b) U·(∂_X Φ)`. -/
theorem derivative_leibniz (hX : F.homogeneous P (H+T+k) X) {U : FormalFunction F P (In F.odd H)}
    (hU : HasParity (H+T+b) U) : derivative X (derivativeAlong U Φ) =
      derivativeAlong (derivative X U) Φ +
        (-1 : ℂ) ^ (k * b) • derivativeAlong U (derivative X Φ) := by
  refine ext_eval fun f n => ?_
  rw [derivative_over, derivativeAlong_over, map_add, map_smul, derivativeAlong_over,
    derivativeAlong_over, derivative_over, derivative_over, map_add, map_smul]
  exact eval_derivative_leibniz (over f Φ) (hX.change f) (hU.over f) n

end HTProof.Pairing.FormalFunction
end
