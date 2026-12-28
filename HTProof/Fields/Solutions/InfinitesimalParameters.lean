module

public import HTProof.Fields.DualCoefficient
public import HTProof.Fields.OddValue
public import HTProof.Fields.SmallIdeals

/-!
# Infinitesimal parameters

Layer F, for statement D5 of `SPEC.md`. A parameter `ξ` is **infinitesimal of the parity
`k`** if it is small, `ξ² = 0`, and `ξ` is even or odd as `k` says (`Parameters.IsInfinitesimal`).
For odd `k` these are the small odd parameters.

* `Parameters.IsInfinitesimal.mul_left`, `Parameters.IsInfinitesimal.mul_right`: products of `ξ`
  with parameters of a given parity are infinitesimal, and `ξ r ξ = 0` for every parameter `r`
  (`Parameters.IsInfinitesimal.sandwich`).
* `Parameters.infinitesimal_cancel`: two elements with coefficients in the parameters are equal, if
  their images for all changes of the parameters are equal after the multiplication by the
  infinitesimal parameters of the parity `k` from the right. For the proof one takes a new odd
  parameter `θ` for odd `k`, and the product `θ₁ θ₂` of two new odd parameters for even `k`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul TensorProduct OddExtension
open Quantum (Change)
open scoped Classical

variable {R V W : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] [Ring W] [Algebra ℂ W]
  {P : Parameters R} {Q : Parameters V} {S : Parameters W} {M N : Type} [AddCommGroup M]
  [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-! ### Changes of the parameters -/

/-- Two changes of the parameters with the same homomorphism are equal. -/
theorem Quantum.Change.ext {f g : Change P Q} (h : ∀ r, f.alg r = g.alg r) : f = g := by
  obtain ⟨a, _, _, _⟩ := f
  obtain ⟨b, _, _, _⟩ := g
  obtain rfl : a = b := AlgHom.ext h
  rfl

/-- The change of the parameters which adds an odd parameter `θ`, followed by the one with a value
for `θ`. -/
theorem Quantum.Change.inclusion_evaluate (f : Change P Q) {η : V} (hη : Q.IsSmallOdd η) :
    Deformation.compose (Quantum.inclusion P) (f.evaluate hη) = f :=
  Quantum.Change.ext (f.evaluate_base hη)

/-- An odd parameter `θ` is added and left out again. -/
theorem Quantum.Change.inclusion_forget (P : Parameters R) :
    Deformation.compose (Quantum.inclusion P) (Change.forget P) = Deformation.identity P :=
  Quantum.Change.ext fun r => body_base P.parity r

/-! ### Multiplication from the right -/

/-- The multiplication from the right by a sum. -/
theorem rightMul_add_param (η η' : R) (X : M ⊗[ℂ] R) :
    rightMul M (η + η') X = rightMul M η X + rightMul M η' X := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => rw [map_add, map_add, map_add, hX, hY, add_add_add_comm]
  | tmul m r => rw [rightMul_tmul, rightMul_tmul, rightMul_tmul, mul_add, tmul_add]

/-- The multiplication from the right by a complex multiple. -/
theorem rightMul_smul_param (c : ℂ) (η : R) (X : M ⊗[ℂ] R) :
    rightMul M (c • η) X = c • rightMul M η X := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => rw [map_add, map_add, hX, hY, smul_add]
  | tmul m r => rw [rightMul_tmul, rightMul_tmul, mul_smul_comm, tmul_smul]

/-- The multiplication from the right by zero. -/
theorem rightMul_zero_param (X : M ⊗[ℂ] R) : rightMul M (0 : R) X = 0 := by
  have h := rightMul_smul_param (0 : ℂ) (0 : R) X
  rwa [zero_smul, zero_smul] at h

/-- The multiplication from the right by one. -/
theorem rightMul_one_param (X : M ⊗[ℂ] R) : rightMul M (1 : R) X = X := by
  rw [rightMul, LinearMap.mulRight_one, LinearMap.lTensor_id_apply]

/-- Linear maps commute with the multiplication from the right. -/
theorem rightMul_rTensor (f : M →ₗ[ℂ] N) (η : R) (X : M ⊗[ℂ] R) :
    f.rTensor R (rightMul M η X) = rightMul N η (f.rTensor R X) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => simp only [map_add, hX, hY]
  | tmul m r => rfl

/-- The product of an element with the new odd parameter `θ`. -/
theorem mark_eq_rightMul (X : M ⊗[ℂ] R) : (mark P.parity).lTensor M X =
    rightMul M (gen P.parity) ((Quantum.inclusion P).alg.toLinearMap.lTensor M X) := by
  rw [rightMul, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  rfl

/-! ### Signs -/

/-- Two parameters which are even or odd commute up to the sign. -/
theorem Parameters.commute_sign {a b : ℕ} {r s : R} (hr : P.parity r = (-1 : ℂ) ^ a • r)
    (hs : P.parity s = (-1 : ℂ) ^ b • s) : r * s = (-1 : ℂ) ^ (a * b) • (s * r) :=
  P.graded (p := a) (q := b) hr hs

/-- The parity of a product. -/
theorem Parameters.parity_mul {a b : ℕ} {r s : R} (hr : P.parity r = (-1 : ℂ) ^ a • r)
    (hs : P.parity s = (-1 : ℂ) ^ b • s) : P.parity (r * s) = (-1 : ℂ) ^ (a + b) • (r * s) := by
  rw [map_mul, hr, hs, smul_mul_smul_comm, pow_add]

/-- The parity of the image under a change of the parameters. -/
theorem Quantum.Change.parity_image (f : Change P Q) {a : ℕ} {r : R}
    (hr : P.parity r = (-1 : ℂ) ^ a • r) : Q.parity (f.alg r) = (-1 : ℂ) ^ a • f.alg r := by
  rw [f.graded, hr, map_smul]

/-! ### Infinitesimal parameters -/

namespace Parameters

/-- **An infinitesimal parameter of the parity `k`**: it is small, its square is zero, and it is
even or odd as `k` says. -/
structure IsInfinitesimal (P : Parameters R) (k : ℕ) (ξ : R) : Prop where
  small : ξ ∈ P.ideal
  parity : P.parity ξ = (-1 : ℂ) ^ k • ξ
  square : ξ * ξ = 0

/-- A small odd parameter is infinitesimal. -/
theorem IsSmallOdd.infinitesimal {k : ℕ} (hk : Odd k) {η : R} (hη : P.IsSmallOdd η) :
    P.IsInfinitesimal k η :=
  ⟨hη.1, by rw [hη.2, hk.neg_one_pow, neg_one_smul], odd_square hη.2⟩

/-- The new odd parameter `θ`. -/
theorem theta_infinitesimal (P : Parameters R) {k : ℕ} (hk : Odd k) :
    P.extend.IsInfinitesimal k (gen P.parity) := P.theta_smallOdd.infinitesimal hk

/-- The product `θ₁ θ₂` of two new odd parameters. -/
theorem dual_infinitesimal (P : Parameters R) {k : ℕ} (hk : Even k) :
    P.extend.extend.IsInfinitesimal k P.dual :=
  ⟨P.dual_mem, by rw [P.dual_even, hk.neg_one_pow, one_smul], P.dual_mul_self⟩

namespace IsInfinitesimal

variable {k l a : ℕ} {ξ r : R} (h : P.IsInfinitesimal k ξ)

include h

/-- For odd `k` an infinitesimal parameter is a small odd parameter. -/
theorem smallOdd (hk : Odd k) : P.IsSmallOdd ξ :=
  ⟨h.small, by rw [h.parity, hk.neg_one_pow, neg_one_smul]⟩

/-- For even `k` an infinitesimal parameter is even. -/
theorem even (hk : Even k) : P.parity ξ = ξ := by rw [h.parity, hk.neg_one_pow, one_smul]

/-- Only the parity of `k` matters. -/
theorem congr (hk : (-1 : ℂ) ^ k = (-1) ^ l) : P.IsInfinitesimal l ξ :=
  ⟨h.small, hk ▸ h.parity, h.square⟩

/-- The image under a change of the parameters. -/
theorem change (f : Change P Q) : Q.IsInfinitesimal k (f.alg ξ) :=
  ⟨f.ideal ξ h.small, f.parity_image h.parity, by rw [← map_mul, h.square, map_zero]⟩

/-- The ideal which is generated by `ξ`. Its square is zero. -/
def ideal : Infinitesimals P := .span h.small h.parity h.square

omit h in
/-- The parameter is in this ideal. -/
theorem mem_ideal (h : P.IsInfinitesimal k ξ) : ξ ∈ h.ideal.ideal :=
  Ideal.mem_span_singleton_self ξ

omit h in
/-- The products with `ξ` are in this ideal. -/
theorem mul_mem_ideal (h : P.IsInfinitesimal k ξ) (r : R) :
    r * ξ ∈ h.ideal.ideal ∧ ξ * r ∈ h.ideal.ideal :=
  ⟨Ideal.mul_mem_left _ r h.mem_ideal, h.ideal.mul_right h.mem_ideal r⟩

/-- The product `ξ r ξ` is zero. -/
theorem sandwich (r : R) : ξ * r * ξ = 0 :=
  h.ideal.square _ (h.mul_mem_ideal r).2 _ h.mem_ideal

/-- The product with a parameter of the parity `a` from the left. -/
theorem mul_left (hr : P.parity r = (-1 : ℂ) ^ a • r) : P.IsInfinitesimal (a + k) (r * ξ) :=
  ⟨Ideal.mul_mem_left _ r h.small, parity_mul hr h.parity,
    h.ideal.square _ (h.mul_mem_ideal r).1 _ (h.mul_mem_ideal r).1⟩

/-- The product with a parameter of the parity `a` from the right. -/
theorem mul_right (hr : P.parity r = (-1 : ℂ) ^ a • r) : P.IsInfinitesimal (k + a) (ξ * r) :=
  ⟨h.ideal.le (h.mul_mem_ideal r).2, parity_mul h.parity hr,
    h.ideal.square _ (h.mul_mem_ideal r).2 _ (h.mul_mem_ideal r).2⟩

end IsInfinitesimal

/-! ### New infinitesimal parameters -/

/-- **A new infinitesimal parameter** `ξ` of the parity `k`: there is a change of the parameters
such that the multiplication by `ξ` from the right is injective on the elements with the given
parameters. An ideal of the given parameters whose square is zero is mapped to an ideal whose square
is zero. -/
theorem exists_infinitesimal (P : Parameters R) (k : ℕ) : ∃ (V : Type) (_ : Ring V)
    (_ : Algebra ℂ V) (Q : Parameters V) (f : Change P Q) (ξ : V), Q.IsInfinitesimal k ξ ∧
      (∀ {M : Type} [AddCommGroup M] [Module ℂ M] (X : M ⊗[ℂ] R),
        rightMul M ξ (f.alg.toLinearMap.lTensor M X) = 0 → X = 0) ∧
      ∀ J : Infinitesimals P, ∃ J' : Infinitesimals Q, ∀ r ∈ J.ideal, f.alg r ∈ J'.ideal := by
  have h1 {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} (J : Infinitesimals P) (r : R)
      (hr : r ∈ J.ideal) : (Quantum.inclusion P).alg r ∈ J.lift.ideal := by
    change body _ (base P.parity r) ∈ J.ideal ∧ coeff _ (base P.parity r) ∈ J.ideal
    rw [body_base, coeff_base]
    exact ⟨hr, zero_mem _⟩
  rcases Nat.even_or_odd k with hk | hk
  · refine ⟨_, _, _, P.extend.extend, P.dualInclusion, P.dual, P.dual_infinitesimal hk,
      fun {M} _ _ X hX => ?_, fun J => ⟨J.lift.lift, fun r hr => h1 _ _ (h1 J r hr)⟩⟩
    rw [rightMul_even P.dual_even] at hX
    exact P.dual_cancel hX
  · exact ⟨_, _, _, P.extend, Quantum.inclusion P, gen P.parity, P.theta_infinitesimal hk,
      fun {M} _ _ X hX => P.theta_cancel_right hX, fun J => ⟨J.lift, h1 J⟩⟩

/-- **Infinitesimal parameters can be cancelled.** Two elements with coefficients in the parameters
are equal, if for all changes of the parameters and all infinitesimal parameters `ξ` of the parity
`k` their images are equal after the multiplication by `ξ` from the right. -/
theorem infinitesimal_cancel (P : Parameters R) (k : ℕ) {X Y : M ⊗[ℂ] R}
    (h : ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q) {ξ : V},
      Q.IsInfinitesimal k ξ → rightMul M ξ (f.alg.toLinearMap.lTensor M X) =
        rightMul M ξ (f.alg.toLinearMap.lTensor M Y)) : X = Y := by
  obtain ⟨V, _, _, Q, f, ξ, hξ, h1, -⟩ := P.exists_infinitesimal k
  exact sub_eq_zero.mp (h1 _ (by rw [map_sub, map_sub, h f hξ, sub_self]))

/-- An infinitesimal parameter can be cancelled in the presence of an ideal whose square is zero. -/
theorem infinitesimal_cancel_ideal (P : Parameters R) (k : ℕ) (J : Infinitesimals P)
    {X Y : M ⊗[ℂ] R} (h : ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q)
      {ξ : V} (J' : Infinitesimals Q), (∀ r ∈ J.ideal, f.alg r ∈ J'.ideal) →
        Q.IsInfinitesimal k ξ → rightMul M ξ (f.alg.toLinearMap.lTensor M X) =
          rightMul M ξ (f.alg.toLinearMap.lTensor M Y)) : X = Y := by
  obtain ⟨V, _, _, Q, f, ξ, hξ, h1, h2⟩ := P.exists_infinitesimal k
  obtain ⟨J', hJ⟩ := h2 J
  exact sub_eq_zero.mp (h1 _ (by rw [map_sub, map_sub, h f J' hJ hξ, sub_self]))

end Parameters

end HTProof.Pairing
end
