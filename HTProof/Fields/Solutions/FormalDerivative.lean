module

public import HTProof.Fields.Solutions.FormalFunctions
public import HTProof.Fields.Solutions.TotalParity

/-!
# The derivatives of functions on the formal space of the couplings

Layer F, for statement D5 of `SPEC.md`. Let `Φ` be a function on the formal space of the
couplings (`FormalFunction`), and let `n` be a small coupling. For an element `X` of `In ⊗ R` of the
total parity `H+T+k` and an infinitesimal parameter `ξ` of the parity `k` the product `X ξ` is a
small coupling. The derivative of `Φ` at `n` in the direction `X` (`FormalFunction.slope`) is
determined by

`Φ(n + X ξ) = Φ(n) + Φ'(n)(X) ξ`   (`eval_direction`)

for all changes of the parameters and all such `ξ`. It is linear in `X`, and it commutes with the
multiplication of `X` by a parameter from the right (`slope_rightMul`) and with changes of the
parameters (`slope_over`).

**The proof.** The derivative is defined with a new odd parameter `θ` in the place of `ξ` for odd
`k`, and with the product `θ₁ θ₂` of two new odd parameters for even `k`. A small odd parameter is a
value of `θ`. For an even `ξ` the function is linear to first order in `ξ` and in `θ₁ θ₂`. So one
can compare the two after the multiplication by `θ₁ θ₂`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Koszul TensorProduct OddExtension
open Quantum (Change transport)
open scoped Classical

/-- A map between vector spaces which preserves the combinations `X + c Y` is linear. -/
def linearOfCombination {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (g : M → N) (h : ∀ X Y (c : ℂ), g (X + c • Y) = g X + c • g Y) : M →ₗ[ℂ] N :=
  have h0 : g 0 = 0 := by
    have h1 := h 0 0 1
    rwa [smul_zero, add_zero, one_smul, left_eq_add] at h1
  { toFun := g
    map_add' := fun X Y => by
      have h1 := h X Y 1
      rwa [one_smul, one_smul] at h1
    map_smul' := fun c Y => by
      have h1 := h 0 Y c
      rwa [zero_add, h0, zero_add] at h1 }

namespace FormalFunction

variable {ν : Type} {H T : ℕ} {F : PairingData ν H T} {R V W : Type} [Ring R] [Algebra ℂ R]
  [Ring V] [Algebra ℂ V] [Ring W] [Algebra ℂ W] {P : Parameters R} {Q : Parameters V}
  {S : Parameters W} {N : Type} [AddCommGroup N] [Module ℂ N] {k : ℕ}

/-! ### Infinitesimal increments -/

/-- The value at a coupling `n + w` for `w = u + q v`, if `u` and `v` have coefficients in an ideal
whose square is zero and `q` is an even parameter. -/
theorem eval_affine (Φ : FormalFunction F P N) (J : Infinitesimals P) {q : R}
    (hq : P.parity q = q) (n : F.SpaceAt P (H+T)) {u v w : F.SpaceAt P (H+T)}
    (hu : u.val ∈ couplings P.parity F.odd H J.ideal (H+T))
    (hv : v.val ∈ couplings P.parity F.odd H J.ideal (H+T))
    (hw : w.val = u.val + coeffMul _ q v.val) :
    eval (n + w) Φ = eval (n + u) Φ + coeffMul N q (eval (n + v) Φ - eval n Φ) := by
  have h1 (u : F.SpaceAt P (H+T)) : (n + u).val - n.val = u.val := add_sub_cancel_left _ _
  refine Φ.affine J hq (x := n + u) (y := n + v) (by rwa [h1]) (by rwa [h1]) ?_
  rw [AffineRelation, h1]
  exact (congrArg (n.val + ·) hw).trans (add_assoc _ _ _).symm

/-- The increment of a function for the coupling `X ξ`, as a linear map in `X`. -/
def increment (n : F.SpaceAt P (H+T)) {ξ : R} (hξ : P.IsInfinitesimal k ξ)
    (Φ : FormalFunction F P N) : In F.odd H ⊗[ℂ] R →ₗ[ℂ] N ⊗[ℂ] R :=
  linearOfCombination (fun X => eval (n + F.multiple hξ X) Φ - eval n Φ) fun X Y c => by
    rw [eval_affine Φ hξ.ideal (q := algebraMap ℂ R c) (P.parity.commutes c) n
      (PairingData.multiple_mem hξ hξ.mem_ideal X) (PairingData.multiple_mem hξ hξ.mem_ideal Y)
        (by rw [map_add, map_smul, coeffMul_scalar]; rfl), coeffMul_scalar]
    abel

/-- The increment for an element `X` of the total parity `H+T+k`. -/
theorem increment_eq {n n' : F.SpaceAt P (H+T)} {ξ : R} (hξ : P.IsInfinitesimal k ξ)
    (Φ : FormalFunction F P N) {X : In F.odd H ⊗[ℂ] R} (hX : F.homogeneous P (H+T+k) X)
    (hn : n'.val = n.val + rightMul _ ξ X) : increment n hξ Φ X = eval n' Φ - eval n Φ := by
  have h : n + F.multiple hξ X = n' :=
    Subtype.ext ((congrArg (n.val + ·) (PairingData.multiple_val hξ hX)).trans hn.symm)
  change eval (n + F.multiple hξ X) Φ - _ = _
  rw [h]

/-- The increment is zero for the elements of the other parity. -/
theorem increment_ne {l : ℕ} (n : F.SpaceAt P (H+T)) {ξ : R} (hξ : P.IsInfinitesimal k ξ)
    (Φ : FormalFunction F P N) {X : In F.odd H ⊗[ℂ] R} (hX : F.homogeneous P (H+T+l) X)
    (hl : (-1 : ℂ) ^ l = -(-1) ^ k) : increment n hξ Φ X = 0 := by
  change eval (n + F.multiple hξ X) Φ - _ = _
  rw [PairingData.multiple_ne hξ hX hl, add_zero, sub_self]

/-- **The increments for two even infinitesimal parameters** `ξ` and `ζ`: the products `ξ (Φ(n + X
ζ) - Φ(n))` and `ζ (Φ(n + X ξ) - Φ(n))` are equal, because both are the increment for `X ξ ζ`. -/
theorem increment_exchange (hk : Even k) (n : F.SpaceAt P (H+T)) {ξ ζ : R}
    (hξ : P.IsInfinitesimal k ξ) (hζ : P.IsInfinitesimal k ζ) (Φ : FormalFunction F P N)
    {X : In F.odd H ⊗[ℂ] R} (hX : F.homogeneous P (H+T+k) X) :
    coeffMul N ξ (increment n hζ Φ X) = coeffMul N ζ (increment n hξ Φ X) := by
  have hξ2 := hξ.even hk
  have hζ2 := hζ.even hk
  let w : F.SpaceAt P (H+T) := F.multiple (hξ.mul_left (a := 0) (by rw [hζ2, pow_zero, one_smul])) X
  have hw : w.val = rightMul _ (ζ * ξ) X :=
    PairingData.multiple_val _ (hX.congr (by rw [zero_add]))
  have h1 := eval_affine Φ hζ.ideal hξ2 n (u := 0) (w := w) (zero_mem _)
    (PairingData.multiple_mem hζ hζ.mem_ideal X) (by
      rw [hw, PairingData.multiple_val hζ hX, ← rightMul_mul, rightMul_even hξ2]
      exact (zero_add _).symm)
  have h2 := eval_affine Φ hξ.ideal hζ2 n (u := 0) (w := w) (zero_mem _)
    (PairingData.multiple_mem hξ hξ.mem_ideal X) (by
      rw [hw, PairingData.multiple_val hξ hX, (P.commute_even hζ2 ξ).eq, ← rightMul_mul,
        rightMul_even hζ2]
      exact (zero_add _).symm)
  exact add_left_cancel (h1.symm.trans h2)

/-! ### The derivative at a coupling -/

/-- **The derivative of a function** at the coupling `n`, as a linear map in the direction `X`. For
the directions of the total parity `H+T+1` it is the coefficient of a new odd parameter `θ` in the
value at `n + X θ`. For the directions of the total parity `H+T` it is the coefficient of `θ₁ θ₂` in
the value at `n + X θ₁ θ₂`, with two new odd parameters. -/
@[no_expose] def slope (n : F.SpaceAt P (H+T)) (Φ : FormalFunction F P N) :
    In F.odd H ⊗[ℂ] R →ₗ[ℂ] N ⊗[ℂ] R :=
  (coeff P.parity).lTensor N ∘ₗ increment (transport F (Quantum.inclusion P) n)
      (P.theta_infinitesimal odd_one) (over (Quantum.inclusion P) Φ) ∘ₗ
        (Quantum.inclusion P).alg.toLinearMap.lTensor _ +
    P.dualCoeff.lTensor N ∘ₗ increment (transport F P.dualInclusion n)
      (P.dual_infinitesimal Even.zero) (over P.dualInclusion Φ) ∘ₗ
        P.dualInclusion.alg.toLinearMap.lTensor _

variable (Φ : FormalFunction F P N) (n : F.SpaceAt P (H+T)) {X : In F.odd H ⊗[ℂ] R}

/-- The image of the coupling `n + X ξ` under a change of the parameters. -/
theorem transport_direction (f : Change P Q) {n n' : F.SpaceAt P (H+T)} {ξ : R}
    (hn : n'.val = n.val + rightMul _ ξ X) : (transport F f n').val =
      (transport F f n).val + rightMul _ (f.alg ξ) (f.alg.toLinearMap.lTensor _ X) := by
  change f.alg.toLinearMap.lTensor _ n'.val = f.alg.toLinearMap.lTensor _ n.val + _
  rw [hn, map_add, f.rightMul_change]

/-- The value of a function at `n + X ξ` goes to its value at `n` if `ξ` goes to zero. -/
theorem eval_forget (f : Change P Q) {n' : F.SpaceAt P (H+T)} {ξ : R} (h : f.alg ξ = 0)
    (hn : n'.val = n.val + rightMul _ ξ X) :
    f.alg.toLinearMap.lTensor N (eval n' Φ - eval n Φ) = 0 := by
  have h1 : transport F f n' = transport F f n := Subtype.ext (by
    rw [transport_direction f hn, h, rightMul_zero_param, add_zero])
  rw [map_sub, ← eval_over, ← eval_over, h1, sub_self]

/-- **The derivative with a new odd parameter** `θ`. -/
theorem eval_theta (hk : Odd k) (hX : F.homogeneous P (H+T+k) X) {n' : F.SpaceAt P.extend (H+T)}
    (hn : n'.val = (transport F (Quantum.inclusion P) n).val + rightMul _ (gen P.parity)
      ((Quantum.inclusion P).alg.toLinearMap.lTensor _ X)) :
    eval n' (over (Quantum.inclusion P) Φ) = (Quantum.inclusion P).alg.toLinearMap.lTensor N
      (eval n Φ) + rightMul N (gen P.parity)
        ((Quantum.inclusion P).alg.toLinearMap.lTensor N (slope n Φ X)) := by
  let ι := Quantum.inclusion P
  let U := eval n' (over ι Φ) - eval (transport F ι n) (over ι Φ)
  have hk1 : (-1 : ℂ) ^ (H+T+k) = (-1) ^ (H+T+1) := by
    rw [pow_add, pow_add _ _ 1, hk.neg_one_pow, pow_one]
  have h1 : slope n Φ X = (coeff P.parity).lTensor N U := by
    rw [slope, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, increment_eq (n' := n') _ _
        ((hX.congr hk1).change ι) hn, increment_ne _ _ _ (hX.change P.dualInclusion)
          (by rw [hk.neg_one_pow, pow_zero]), map_zero, add_zero]
  have h2 : (body P.parity).lTensor N U = 0 := by
    refine eval_forget (over ι Φ) _ (Change.forget P) (ξ := gen P.parity) ?_ hn
    change body P.parity (gen P.parity) = 0
    rw [← pair_gen, body_pair]
  have h3 := split_tensor P.parity U
  rw [h2, map_zero, zero_add, ← h1, mark_eq_rightMul] at h3
  exact (add_sub_cancel _ _).symm.trans (congrArg₂ (· + ·) (eval_over ι Φ n) h3.symm)

/-- **The derivative with the product `θ₁ θ₂` of two new odd parameters.** -/
theorem eval_dual (hk : Even k) (hX : F.homogeneous P (H+T+k) X)
    {n' : F.SpaceAt P.extend.extend (H+T)} (hn : n'.val = (transport F P.dualInclusion n).val +
      rightMul _ P.dual (P.dualInclusion.alg.toLinearMap.lTensor _ X)) :
    eval n' (over P.dualInclusion Φ) = P.dualInclusion.alg.toLinearMap.lTensor N (eval n Φ) +
      rightMul N P.dual (P.dualInclusion.alg.toLinearMap.lTensor N (slope n Φ X)) := by
  let ι := P.dualInclusion
  let U := eval n' (over ι Φ) - eval (transport F ι n) (over ι Φ)
  have hk1 : (-1 : ℂ) ^ (H+T+k) = (-1) ^ (H+T+0) := by
    rw [pow_add, pow_add _ _ 0, hk.neg_one_pow, pow_zero]
  have h1 : slope n Φ X = P.dualCoeff.lTensor N U := by
    rw [slope, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, increment_eq (n' := n') _ _
        ((hX.congr hk1).change ι) hn, increment_ne _ _ _ (hX.change (Quantum.inclusion P))
          (by rw [hk.neg_one_pow, pow_one, neg_neg]), map_zero, zero_add]
  have h3 := P.dual_divides (X := U) (eval_forget (over ι Φ) _ _ P.forget_dual.1 hn)
    (eval_forget (over ι Φ) _ _ P.forget_dual.2 hn)
  rw [← h1, ← rightMul_even P.dual_even] at h3
  exact (add_sub_cancel _ _).symm.trans (congrArg₂ (· + ·) (eval_over ι Φ n) h3)

/-- The change of the parameters with two new odd elements, on elements with the given
parameters. -/
theorem _root_.HTProof.Pairing.Quantum.Change.twice_inclusion {M : Type} [AddCommGroup M]
    [Module ℂ M] (f : Change P Q) (X : M ⊗[ℂ] R) : f.twice.alg.toLinearMap.lTensor M
      (P.dualInclusion.alg.toLinearMap.lTensor M X) =
        Q.dualInclusion.alg.toLinearMap.lTensor M (f.alg.toLinearMap.lTensor M X) := by
  have h : Deformation.compose P.dualInclusion f.twice = Deformation.compose f Q.dualInclusion :=
    Quantum.Change.ext fun r =>
      (f.prolong.prolong_base _).trans (congrArg _ (f.prolong_base r))
  exact (P.dualInclusion.compose_tensor f.twice X).symm.trans
    ((congrArg (fun g => g.alg.toLinearMap.lTensor M X) h).trans (f.compose_tensor _ X))

variable {n} in
/-- **The derivative of a function.** Let `X` have the total parity `H+T+k`. For every change `f` of
the parameters and every infinitesimal parameter `ξ` of the parity `k` the value at `n + X ξ` is
`Φ(n) + Φ'(n)(X) ξ`. -/
theorem eval_direction (hX : F.homogeneous P (H+T+k) X) (f : Change P Q) {ξ : V}
    (hξ : Q.IsInfinitesimal k ξ) {n' : F.SpaceAt Q (H+T)}
    (hn : n'.val = (transport F f n).val + rightMul _ ξ (f.alg.toLinearMap.lTensor _ X)) :
    eval n' (over f Φ) = f.alg.toLinearMap.lTensor N (eval n Φ) +
      rightMul N ξ (f.alg.toLinearMap.lTensor N (slope n Φ X)) := by
  -- the coupling `n + X ω` for a new parameter `ω`
  have h0 {U : Type} [Ring U] [Algebra ℂ U] {P' : Parameters U} (ι : Change P P') {ω : U}
      (hω : P'.IsInfinitesimal k ω) : ∃ m : F.SpaceAt P' (H+T), m.val =
        (transport F ι n).val + rightMul _ ω (ι.alg.toLinearMap.lTensor _ X) :=
    ⟨transport F ι n + F.multiple hω (ι.alg.toLinearMap.lTensor _ X),
      congrArg ((transport F ι n).val + ·) (PairingData.multiple_val hω (hX.change ι))⟩
  rcases Nat.even_or_odd k with hk | hk
  · -- the increment for `s = θ₁ θ₂`, over the parameters of `Q` with two new odd elements
    let ι := Q.dualInclusion
    have hs := Q.dual_infinitesimal hk
    have hX' := (hX.change f).change ι
    obtain ⟨m, hm⟩ := h0 P.dualInclusion (P.dual_infinitesimal hk)
    have h1 : increment (transport F ι (transport F f n)) hs (over ι (over f Φ))
        (ι.alg.toLinearMap.lTensor _ (f.alg.toLinearMap.lTensor _ X)) = rightMul N Q.dual
          (ι.alg.toLinearMap.lTensor N (f.alg.toLinearMap.lTensor N (slope n Φ X))) := by
      have h2 := congrArg (f.twice.alg.toLinearMap.lTensor N) (eval_dual Φ n hk hX hm)
      have h3 : Deformation.compose P.dualInclusion f.twice = Deformation.compose f ι :=
        Quantum.Change.ext fun r => (f.prolong.prolong_base _).trans
          (congrArg _ (f.prolong_base r))
      have h4 : eval (transport F f.twice m) (over ι (over f Φ)) = _ :=
        (over_eq Φ (g := f.twice) h3 ▸ eval_over f.twice (over P.dualInclusion Φ) m).trans h2
      rw [increment_eq (n' := transport F f.twice m) hs _ hX', h4, map_add, add_sub_right_comm]
      · refine (congrArg₂ (· + ·) (sub_eq_zero.mpr ?_) ?_).trans (zero_add _)
        · refine (f.twice_inclusion _).trans ?_
          exact ((eval_over ι (over f Φ) _).trans (congrArg _ (eval_over f Φ n))).symm
        · rw [f.twice.rightMul_change, f.twice_dual, f.twice_inclusion]
      · refine (transport_direction (F := F) f.twice hm).trans (congrArg₂ (· + ·)
          (f.twice_inclusion n.val) ?_)
        rw [f.twice_dual, f.twice_inclusion]
    -- the increments for `ξ` and for `s`
    have h5 := increment_exchange hk (transport F ι (transport F f n)) (hξ.change ι) hs
      (over ι (over f Φ)) hX'
    rw [h1, increment_eq (n' := transport F ι n') (hξ.change ι) _ hX' (transport_direction ι hn),
      rightMul_even Q.dual_even, coeffMul_comm (Q.extend.extend.commute_even Q.dual_even _).symm,
      ← rightMul_even ((hξ.change ι).even hk), ← ι.rightMul_change] at h5
    -- the factor `s` is cancelled
    rw [← sub_eq_iff_eq_add', ← sub_eq_zero]
    refine Q.dual_cancel (M := N) ?_
    rw [map_sub, map_sub, sub_eq_zero, h5]
    refine congrArg _ ((map_sub _ _ _).trans ?_)
    exact congrArg₂ (· - ·) (eval_over ι (over f Φ) n').symm
      ((congrArg _ (eval_over f Φ n).symm).trans (eval_over ι (over f Φ) _).symm)
  · obtain ⟨m, hm⟩ := h0 (Quantum.inclusion P) (P.theta_infinitesimal hk)
    let g := f.evaluate (hξ.smallOdd hk)
    have e1 : g.alg (gen P.parity) = ξ := by
      have h1 : gen P.parity = mark P.parity 1 := by
        change _ = base P.parity 1 * gen P.parity
        rw [map_one, one_mul]
      rw [h1, f.evaluate_mark, map_one, one_mul]
    have e2 := f.inclusion_evaluate (hξ.smallOdd hk)
    have h1 : transport F g m = n' := by
      refine Subtype.ext ((transport_direction g hm).trans ?_)
      rw [e1, ← Quantum.Change.compose_tensor, e2, hn]
      refine congrArg (· + _) ?_
      change g.alg.toLinearMap.lTensor _ ((Quantum.inclusion P).alg.toLinearMap.lTensor _ n.val) = _
      rw [← Quantum.Change.compose_tensor, e2]
      rfl
    have h2 := congrArg (g.alg.toLinearMap.lTensor N) (eval_theta Φ n hk hX hm)
    rwa [← eval_over, over_eq Φ e2, h1, map_add, g.rightMul_change, e1,
      ← Quantum.Change.compose_tensor, ← Quantum.Change.compose_tensor, e2] at h2

end FormalFunction

end HTProof.Pairing
end
