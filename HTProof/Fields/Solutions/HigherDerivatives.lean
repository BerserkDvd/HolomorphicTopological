module

public import HTProof.Fields.Solutions.FormalDerivative

/-!
# Higher derivatives of functions on the formal space of the couplings

Layer F, for statement D5 of `SPEC.md`. The derivative of a function `Φ` on the formal
space of the couplings in a direction `X` is again such a function
(`FormalFunction.derivative X Φ`). So one can take derivatives of every order. Let `X` and `Y` have
the total parities `H+T+k` and `H+T+l`.

* `eval_derivative`: `Φ(n + X ξ) = Φ(n) + (∂_X Φ)(n) ξ` for infinitesimal parameters `ξ` of the
  parity `k`. `eval_two` is the version for two directions, with the second derivative.
* `derivative_over`: the derivatives commute with changes of the parameters.
* `derivative_comm`: `∂_X ∂_Y Φ = (-1)^(k l) ∂_Y ∂_X Φ`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Koszul TensorProduct OddExtension
open Quantum (Change transport)
open scoped Classical

/-- **Two infinitesimal parameters can be cancelled.** -/
theorem Parameters.infinitesimal_cancel_two {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)
    (k l : ℕ) {M : Type} [AddCommGroup M] [Module ℂ M] {X Y : M ⊗[ℂ] R}
    (h : ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q) {ξ ζ : V},
      Q.IsInfinitesimal k ξ → Q.IsInfinitesimal l ζ →
        rightMul M (ξ * ζ) (f.alg.toLinearMap.lTensor M X) =
          rightMul M (ξ * ζ) (f.alg.toLinearMap.lTensor M Y)) : X = Y := by
  refine P.infinitesimal_cancel k fun {_} _ _ {Q} f ξ hξ =>
    Q.infinitesimal_cancel l fun g ζ hζ => ?_
  have h1 := h (Deformation.compose f g) (hξ.change g) hζ
  rwa [f.compose_tensor, f.compose_tensor, ← rightMul_mul, ← rightMul_mul, ← g.rightMul_change,
    ← g.rightMul_change] at h1

namespace FormalFunction

variable {ν : Type} {H T : ℕ} {F : PairingData ν H T} {R V W : Type} [Ring R] [Algebra ℂ R]
  [Ring V] [Algebra ℂ V] [Ring W] [Algebra ℂ W] {P : Parameters R} {Q : Parameters V}
  {S : Parameters W} {N N' : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']
  {k l a : ℕ}

/-! ### Properties of the derivative at a coupling -/

section Slope

variable (Φ : FormalFunction F P N) (n : F.SpaceAt P (H+T)) {X : In F.odd H ⊗[ℂ] R}

/-- For a direction `X` and an infinitesimal parameter `ξ` there is a coupling `n + X ξ`. -/
theorem exists_direction (hX : F.homogeneous P (H+T+k) X) {ξ : R} (hξ : P.IsInfinitesimal k ξ) :
    ∃ n' : F.SpaceAt P (H+T), n'.val = n.val + rightMul _ ξ X :=
  ⟨n + F.multiple hξ X, congrArg (n.val + ·) (PairingData.multiple_val hξ hX)⟩

variable {Φ n} in
/-- **The derivative is determined by its property.** -/
theorem slope_unique (hX : F.homogeneous P (H+T+k) X) {Z : N ⊗[ℂ] R} (h : ∀ {V : Type} [Ring V]
    [Algebra ℂ V] {Q : Parameters V} (f : Change P Q) {ξ : V}, Q.IsInfinitesimal k ξ →
      ∀ n' : F.SpaceAt Q (H+T), n'.val = (transport F f n).val +
        rightMul _ ξ (f.alg.toLinearMap.lTensor _ X) → eval n' (over f Φ) =
          f.alg.toLinearMap.lTensor N (eval n Φ) + rightMul N ξ (f.alg.toLinearMap.lTensor N Z)) :
    slope n Φ X = Z :=
  P.infinitesimal_cancel k fun f _ hξ =>
    let ⟨n', hn⟩ := exists_direction (transport F f n) (hX.change f) hξ
    add_left_cancel ((eval_direction Φ hX f hξ hn).symm.trans (h f hξ n' hn))

/-- The derivative commutes with changes of the parameters. -/
theorem slope_over (f : Change P Q) (X : In F.odd H ⊗[ℂ] R) :
    slope (transport F f n) (over f Φ) (f.alg.toLinearMap.lTensor _ X) =
      f.alg.toLinearMap.lTensor N (slope n Φ X) := by
  refine LinearMap.congr_fun (PairingData.homogeneous_ext (F := F) (P := P) (H+T)
    (A := slope (transport F f n) (over f Φ) ∘ₗ f.alg.toLinearMap.lTensor _)
    (B := f.alg.toLinearMap.lTensor N ∘ₗ slope n Φ) fun k X hX => ?_) X
  refine slope_unique (hX.change f) fun g ξ hξ n' hn => ?_
  rw [← Quantum.Change.compose_tensor] at hn
  have h1 := eval_direction (n := n) Φ hX (Deformation.compose f g) hξ (n' := n')
    (hn.trans (congrArg (· + _) (f.compose_tensor g n.val).symm))
  rw [f.compose_tensor, f.compose_tensor] at h1
  exact h1.trans (congrArg (· + _) (congrArg _ (eval_over f Φ n).symm))

/-- **The derivative commutes with the multiplication by a parameter from the right.** -/
theorem slope_rightMul (r : R) (X : In F.odd H ⊗[ℂ] R) :
    slope n Φ (rightMul _ r X) = rightMul N r (slope n Φ X) := by
  -- a parameter which is even or odd
  have key {a : ℕ} {r : R} (hr : P.parity r = (-1 : ℂ) ^ a • r) :
      slope n Φ ∘ₗ rightMul _ r = rightMul N r ∘ₗ slope n Φ := by
    refine PairingData.homogeneous_ext (F := F) (P := P) (H+T) fun k X hX => ?_
    refine slope_unique (k := k + a) ((hX.rightMul hr).congr (by rw [add_assoc]))
      fun f ξ hξ n' hn => ?_
    rw [f.rightMul_change, rightMul_mul] at hn
    have h1 := eval_direction Φ hX f ((hξ.mul_left (f.parity_image hr)).congr (l := k) (by
      rw [add_comm k, ← add_assoc, pow_add, pow_add, negOne_sq, one_mul])) hn
    rw [h1, LinearMap.comp_apply, f.rightMul_change, rightMul_mul]
  have h1 (a : ℕ) := LinearMap.congr_fun (key (signPart_sign (σ := P.parity.toLinearMap) (d := a)
    P.invol r)) X
  rw [← signPart_add (σ := P.parity.toLinearMap) (d := 0) r, rightMul_add_param,
    rightMul_add_param, map_add]
  exact congrArg₂ (· + ·) (h1 0) (h1 1)

variable (Ψ : FormalFunction F P N)

/-- The derivative of a combination of two functions. -/
theorem slope_combination (c : ℂ) : slope n (Φ + c • Ψ) = slope n Φ + c • slope n Ψ := by
  refine PairingData.homogeneous_ext (F := F) (P := P) (H+T) fun k X hX => ?_
  refine slope_unique hX fun f ξ hξ n' hn => ?_
  rw [map_add, map_add, map_smul, map_smul, eval_direction Φ hX f hξ hn,
    eval_direction Ψ hX f hξ hn, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  simp only [map_add, map_smul]
  module

end Slope

/-! ### The derivative as a function -/

/-- **The derivative of a function in the direction `X`.** It is linear in `X` and in the
function. -/
def derivative :
    In F.odd H ⊗[ℂ] R →ₗ[ℂ] FormalFunction F P N →ₗ[ℂ] FormalFunction F P N :=
  LinearMap.mk₂ ℂ (fun X Φ =>
    { value := fun f n => slope n (over f Φ) (f.alg.toLinearMap.lTensor _ X)
      natural := fun f g n => by
        rw [← slope_over, over_over, f.compose_tensor] })
    (fun X Y Φ => ext fun f n => (congrArg (slope n (over f Φ)) (map_add _ X Y)).trans
      (map_add _ _ _))
    (fun c X Φ => ext fun f n => (congrArg (slope n (over f Φ)) (map_smul _ c X)).trans
      (map_smul (slope n (over f Φ)) c _))
    (fun X Φ Ψ => ext fun f n => by
      have h := slope_combination (over f Φ) n (over f Ψ) 1
      rw [one_smul, one_smul] at h
      exact LinearMap.congr_fun h _)
    (fun c X Φ => ext fun f n => by
      have h0 := slope_combination (over f (0 : FormalFunction F P N)) n 0 1
      have h := slope_combination 0 n (over f Φ) c
      rw [map_zero, one_smul, one_smul, add_zero, left_eq_add] at h0
      rw [h0, zero_add, zero_add] at h
      exact LinearMap.congr_fun h _)

variable (Φ : FormalFunction F P N) (n : F.SpaceAt P (H+T)) {X Y : In F.odd H ⊗[ℂ] R}

/-- The value of the derivative. -/
theorem eval_derivative_slope (X : In F.odd H ⊗[ℂ] R) :
    eval n (derivative X Φ) = slope n Φ X := by
  change slope n (over (Deformation.identity P) Φ) ((LinearMap.id : R →ₗ[ℂ] R).lTensor _ X) = _
  rw [over_identity, LinearMap.lTensor_id_apply]

/-- **The derivatives commute with changes of the parameters.** -/
theorem derivative_over (f : Change P Q) (X : In F.odd H ⊗[ℂ] R) :
    over f (derivative X Φ) = derivative (f.alg.toLinearMap.lTensor _ X) (over f Φ) :=
  ext fun g n => congrArg (slope n (over (Deformation.compose f g) Φ)) (f.compose_tensor g X)

variable {n} in
/-- **The first derivative.** Let `X` have the total parity `H+T+k`. For every change `f` of the
parameters and every infinitesimal parameter `ξ` of the parity `k` the value at `n + X ξ` is
`Φ(n) + (∂_X Φ)(n) ξ`. -/
theorem eval_derivative (hX : F.homogeneous P (H+T+k) X) (f : Change P Q) {ξ : V}
    (hξ : Q.IsInfinitesimal k ξ) {n' : F.SpaceAt Q (H+T)}
    (hn : n'.val = (transport F f n).val + rightMul _ ξ (f.alg.toLinearMap.lTensor _ X)) :
    eval n' (over f Φ) = f.alg.toLinearMap.lTensor N (eval n Φ) +
      rightMul N ξ (f.alg.toLinearMap.lTensor N (eval n (derivative X Φ))) := by
  rw [eval_derivative_slope]
  exact eval_direction Φ hX f hξ hn

variable {n} in
/-- **The second derivative.** The value at `n + X ξ + Y ζ` is
`Φ(n) + (∂_X Φ)(n) ξ + (∂_Y Φ)(n) ζ + (∂_X ∂_Y Φ)(n) ξ ζ`. -/
theorem eval_two (hX : F.homogeneous P (H+T+k) X) (hY : F.homogeneous P (H+T+l) Y)
    (f : Change P Q) {ξ ζ : V} (hξ : Q.IsInfinitesimal k ξ) (hζ : Q.IsInfinitesimal l ζ)
    {n' : F.SpaceAt Q (H+T)} (hn : n'.val = (transport F f n).val +
      rightMul _ ξ (f.alg.toLinearMap.lTensor _ X) + rightMul _ ζ (f.alg.toLinearMap.lTensor _ Y)) :
    eval n' (over f Φ) = f.alg.toLinearMap.lTensor N (eval n Φ) +
      rightMul N ξ (f.alg.toLinearMap.lTensor N (eval n (derivative X Φ))) +
        rightMul N ζ (f.alg.toLinearMap.lTensor N (eval n (derivative Y Φ))) +
          rightMul N (ξ * ζ) (f.alg.toLinearMap.lTensor N
            (eval n (derivative X (derivative Y Φ)))) := by
  obtain ⟨m, hm⟩ := exists_direction (transport F f n) (hX.change f) hξ
  have h1 := eval_direction (over f Φ) (hY.change f) (Deformation.identity Q) hζ (n := m) (n' := n')
    (by
      change _ = (LinearMap.id : V →ₗ[ℂ] V).lTensor _ m.val +
        rightMul _ ζ ((LinearMap.id : V →ₗ[ℂ] V).lTensor _ _)
      rw [LinearMap.lTensor_id_apply, LinearMap.lTensor_id_apply, hm, hn])
  have h2 : eval n' (over f Φ) = eval m (over f Φ) +
      rightMul N ζ (slope m (over f Φ) (f.alg.toLinearMap.lTensor _ Y)) :=
    h1.trans (congrArg₂ (· + ·) (LinearMap.lTensor_id_apply _ _ _)
      (congrArg _ (LinearMap.lTensor_id_apply _ _ _)))
  rw [h2, eval_derivative Φ hX f hξ hm, ← eval_derivative_slope, ← derivative_over,
    eval_derivative (derivative Y Φ) hX f hξ hm, map_add, rightMul_mul, add_assoc, add_assoc,
    add_assoc]

/-- The values of two derivatives in the other order. -/
theorem eval_derivative_comm (hX : F.homogeneous P (H+T+k) X) (hY : F.homogeneous P (H+T+l) Y) :
    eval n (derivative X (derivative Y Φ)) =
      (-1 : ℂ) ^ (k * l) • eval n (derivative Y (derivative X Φ)) := by
  refine P.infinitesimal_cancel_two k l fun {_} _ _ {Q} f ξ ζ hξ hζ => ?_
  obtain ⟨m, hm⟩ := exists_direction (transport F f n) (hX.change f) hξ
  obtain ⟨n', hn⟩ := exists_direction m (hY.change f) hζ
  rw [hm] at hn
  have h1 := eval_two Φ hX hY f hξ hζ hn
  have h2 := eval_two Φ hY hX f hζ hξ (hn.trans (add_right_comm _ _ _))
  rw [h1, add_right_comm (f.alg.toLinearMap.lTensor N (eval n Φ))] at h2
  rw [add_left_cancel h2, Parameters.commute_sign hζ.parity hξ.parity, rightMul_smul_param,
    map_smul, map_smul, mul_comm k l]

/-- **The derivatives commute** up to a sign: `∂_X ∂_Y Φ = (-1)^(k l) ∂_Y ∂_X Φ`. -/
theorem derivative_comm (hX : F.homogeneous P (H+T+k) X) (hY : F.homogeneous P (H+T+l) Y) :
    derivative X (derivative Y Φ) = (-1 : ℂ) ^ (k * l) • derivative Y (derivative X Φ) := by
  refine ext_eval fun f n => ?_
  rw [map_smul, map_smul, derivative_over, derivative_over, derivative_over, derivative_over]
  exact eval_derivative_comm (over f Φ) n (hX.change f) (hY.change f)

end FormalFunction

end HTProof.Pairing
end
