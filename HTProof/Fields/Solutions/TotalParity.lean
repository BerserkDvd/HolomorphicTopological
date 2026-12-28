module

public import HTProof.Fields.Differential
public import HTProof.Fields.Solutions.InfinitesimalParameters

/-!
# The total parity of interactions with coefficients in the parameters

Layer F, for statement D5 of `SPEC.md`. An element `X` of `In ⊗ R` has the total parity `d`
(`Operator.PairingData.homogeneous`), if the parity of the letters together with the parity of the
coefficients is the multiplication by `(-1)^d`.

* `homogeneous.rightMul`, `homogeneous.change`: the total parity of a product with a parameter and
  of the image under a change of the parameters.
* `homogeneous_cancel`: it can be computed after the multiplication by infinitesimal parameters.
* `parityPart`: the projection to the elements of the total parity `d`. Every element is the sum of
  its two parts, and so it is enough to prove linear statements for elements with a total parity
  (`homogeneous_induction`).
* `multiple`: **the coupling `X ξ`** for an element `X` of the total parity `H+T+k` and an
  infinitesimal parameter `ξ` of the parity `k`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul TensorProduct OddExtension
open Quantum (Change)
open scoped Classical

/-! ### The two parts for a linear map whose square is one -/

section Sign

variable {N : Type*} [AddCommGroup N] [Module ℂ N] {σ : N →ₗ[ℂ] N} {d e : ℕ} {X : N}

variable (σ) in
/-- The projection to the elements on which the linear map `σ` with `σ² = 1` is the multiplication
by `(-1)^d`. -/
def signPart (d : ℕ) : N →ₗ[ℂ] N := (2 : ℂ)⁻¹ • (LinearMap.id + (-1 : ℂ) ^ d • σ)

/-- The map `σ` on the values of the projection. -/
theorem signPart_sign (hσ : ∀ X, σ (σ X) = X) (X : N) :
    σ (signPart σ d X) = (-1 : ℂ) ^ d • signPart σ d X := by
  simp only [signPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul,
    map_add, hσ, smul_add, smul_smul, mul_left_comm _ (2 : ℂ)⁻¹, negOne_sq, mul_one]
  rw [add_comm, mul_comm]

/-- The projection does not change the elements with this sign. -/
theorem signPart_eq (h : σ X = (-1 : ℂ) ^ d • X) : signPart σ d X = X := by
  simp only [signPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, h, smul_smul,
    negOne_sq, one_smul]
  rw [← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

/-- The elements with the opposite sign go to zero. -/
theorem signPart_ne (h : σ X = (-1 : ℂ) ^ e • X) (he : (-1 : ℂ) ^ e = -(-1) ^ d) :
    signPart σ d X = 0 := by
  simp only [signPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, h, he,
    neg_smul, smul_neg, smul_smul, negOne_sq, one_smul, add_neg_cancel, smul_zero]

/-- Every element is the sum of its two parts. -/
theorem signPart_add (X : N) : signPart σ d X + signPart σ (d + 1) X = X := by
  simp only [signPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
  rw [pow_succ, mul_neg_one, neg_smul, ← smul_add, add_add_add_comm, add_neg_cancel,
    add_zero, ← two_smul ℂ,
    inv_smul_smul₀ two_ne_zero]

/-- An element with both signs is zero. -/
theorem sign_eq_zero (h : σ X = (-1 : ℂ) ^ d • X) (h' : σ X = (-1 : ℂ) ^ (d + 1) • X) : X = 0 :=
  (signPart_eq h).symm.trans (signPart_ne h' (by rw [pow_succ, mul_neg_one]))

/-- An equation with the sign `(-1)^d`. -/
theorem eq_sign_smul {Y : N} (h : X = (-1 : ℂ) ^ d • Y) : Y = (-1 : ℂ) ^ d • X := by
  rw [h, smul_smul, negOne_sq, one_smul]

end Sign

namespace Operator.PairingData

variable {ν : Type} {H T : ℕ} (F : PairingData ν H T) {R V : Type} [Ring R] [Algebra ℂ R]
  [Ring V] [Algebra ℂ V] {P : Parameters R} {Q : Parameters V} {d e k a : ℕ}
  {X Y : In F.odd H ⊗[ℂ] R}

/-! ### Elements with a total parity -/

variable (P) in
/-- The total parity, applied to an element. -/
abbrev reflectTotal : In F.odd H ⊗[ℂ] R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  TensorProduct.map (reflectIn F.odd H) P.parity.toLinearMap

/-- The total parity applied twice. -/
theorem reflectTotal_twice (X : In F.odd H ⊗[ℂ] R) :
    F.reflectTotal P (F.reflectTotal P X) = X := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => rw [map_add, map_add, hX, hY]
  | tmul x r =>
    rw [map_tmul, map_tmul, reflectIn_twice]
    exact congrArg (x ⊗ₜ[ℂ] ·) (P.invol r)

variable {F}

theorem homogeneous.zero : F.homogeneous P d 0 :=
  (map_zero (F.reflectTotal P)).trans (smul_zero _).symm

theorem homogeneous.add (hX : F.homogeneous P d X) (hY : F.homogeneous P d Y) :
    F.homogeneous P d (X + Y) :=
  (map_add (F.reflectTotal P) X Y).trans ((congrArg₂ (· + ·) hX hY).trans (smul_add _ _ _).symm)

theorem homogeneous.smul (hX : F.homogeneous P d X) (c : ℂ) : F.homogeneous P d (c • X) :=
  (map_smul (F.reflectTotal P) c X).trans ((congrArg (c • ·) hX).trans (smul_comm _ _ _))

theorem homogeneous.neg (hX : F.homogeneous P d X) : F.homogeneous P d (-X) :=
  (map_neg (F.reflectTotal P) X).trans ((congrArg Neg.neg hX).trans (smul_neg _ _).symm)

theorem homogeneous.sub (hX : F.homogeneous P d X) (hY : F.homogeneous P d Y) :
    F.homogeneous P d (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

/-- Only the parity of `d` matters. -/
theorem homogeneous.congr (hX : F.homogeneous P d X) (h : (-1 : ℂ) ^ d = (-1) ^ e) :
    F.homogeneous P e X := (h ▸ hX : _ = _)

/-- An element of the total parity `d` and of the opposite parity is zero. -/
theorem homogeneous.eq_zero (hX : F.homogeneous P d X) (hY : F.homogeneous P (d + 1) X) :
    X = 0 := sign_eq_zero (σ := F.reflectTotal P) hX hY

/-- The couplings of the total parity `d` have this total parity. -/
theorem homogeneous_of_mem {I : Ideal R} (h : X ∈ couplings P.parity F.odd H I d) :
    F.homogeneous P d X := sub_eq_zero.mp (LinearMap.mem_ker.mp h.2)

/-- The coefficients of an element are in the largest ideal. -/
theorem homogeneous.mem_top (h : F.homogeneous P d X) : X ∈ couplings P.parity F.odd H ⊤ d := by
  have h1 : (⊤ : Submodule ℂ R).subtype.lTensor (In F.odd H) ∘ₗ
      (LinearMap.id.codRestrict ⊤ fun _ => Submodule.mem_top).lTensor _ = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, LinearMap.subtype_comp_codRestrict, LinearMap.lTensor_id]
  exact ⟨⟨_, LinearMap.congr_fun h1 X⟩, LinearMap.mem_ker.mpr (sub_eq_zero.mpr h)⟩

/-- The total parity of the image under a change of the parameters. -/
theorem homogeneous.change (h : F.homogeneous P d X) (f : Change P Q) :
    F.homogeneous Q d (f.alg.toLinearMap.lTensor _ X) :=
  homogeneous_of_mem (F.transport_mem (P := P) (Q := Q) (K := ⊤) f.alg.toLinearMap 1
    (fun _ _ => Submodule.mem_top) (fun r => (f.graded r).trans (one_smul ℂ _).symm) (one_mul _)
      h.mem_top)

/-- The product of an element of the total parity `d` with a parameter of the parity `a` from an
ideal. -/
theorem homogeneous.rightMul_mem (h : F.homogeneous P d X) {I : Ideal R} {r : R} (hr : r ∈ I)
    (hr' : P.parity r = (-1 : ℂ) ^ a • r) :
    rightMul _ r X ∈ couplings P.parity F.odd H I (d + a) :=
  F.transport_mem (P := P) (Q := P) (K := I) (LinearMap.mulRight ℂ r) ((-1) ^ a)
    (fun s _ => Ideal.mul_mem_left _ s hr) (fun s => by
      change P.parity (s * r) = (-1 : ℂ) ^ a • (P.parity s * r)
      rw [map_mul, hr', mul_smul_comm]) (by rw [pow_add, mul_comm]) h.mem_top

/-- The total parity of the product with a parameter of the parity `a`. -/
theorem homogeneous.rightMul (h : F.homogeneous P d X) {r : R}
    (hr : P.parity r = (-1 : ℂ) ^ a • r) : F.homogeneous P (d + a) (rightMul _ r X) :=
  homogeneous_of_mem (h.rightMul_mem (I := ⊤) Submodule.mem_top hr)

/-- The parity of a product from the right, for an element which need not have a total parity. -/
theorem reflectTotal_rightMul (r : R) (X : In F.odd H ⊗[ℂ] R) :
    F.reflectTotal P (Pairing.rightMul _ r X) =
      Pairing.rightMul _ (P.parity r) (F.reflectTotal P X) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => simp only [map_add, hX, hY]
  | tmul x s =>
    rw [rightMul_tmul, map_tmul, map_tmul, rightMul_tmul]
    exact congrArg (_ ⊗ₜ[ℂ] ·) (map_mul P.parity s r)

/-- The total parity commutes with changes of the parameters. -/
theorem reflectTotal_change (f : Change P Q) (X : In F.odd H ⊗[ℂ] R) :
    F.reflectTotal Q (f.alg.toLinearMap.lTensor _ X) =
      f.alg.toLinearMap.lTensor _ (F.reflectTotal P X) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => simp only [map_add, hX, hY]
  | tmul x r => exact congrArg (_ ⊗ₜ[ℂ] ·) (f.graded r)

/-- **The total parity can be computed after the multiplication by infinitesimal parameters.** -/
theorem homogeneous_cancel (k : ℕ) (h : ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V}
    (f : Change P Q) {ξ : V}, Q.IsInfinitesimal k ξ →
      F.homogeneous Q (d + k) (Pairing.rightMul _ ξ (f.alg.toLinearMap.lTensor _ X))) :
    F.homogeneous P d X := by
  refine P.infinitesimal_cancel k fun f ξ hξ => ?_
  have h1 := h f hξ
  rw [homogeneous, reflectTotal_rightMul, hξ.parity, rightMul_smul_param, reflectTotal_change] at h1
  rw [map_smul, map_smul]
  have h2 := congrArg ((-1 : ℂ) ^ k • ·) h1
  simp only [smul_smul] at h2
  rwa [negOne_sq, one_smul, pow_add, mul_comm ((-1 : ℂ) ^ d), ← mul_assoc, negOne_sq,
    one_mul] at h2

/-! ### The two parts of an element -/

variable (F P) in
/-- **The projection to the elements of the total parity `d`.** -/
def parityPart (d : ℕ) : In F.odd H ⊗[ℂ] R →ₗ[ℂ] In F.odd H ⊗[ℂ] R := signPart (F.reflectTotal P) d

/-- The projection has values of the total parity `d`. -/
theorem parityPart_homogeneous (X : In F.odd H ⊗[ℂ] R) :
    F.homogeneous P d (F.parityPart P d X) := signPart_sign F.reflectTotal_twice X

/-- The elements of the total parity `d` are not changed. -/
theorem homogeneous.part (h : F.homogeneous P d X) : F.parityPart P d X = X := signPart_eq h

/-- The elements of the other parity go to zero. -/
theorem homogeneous.part_ne (h : F.homogeneous P e X) (he : (-1 : ℂ) ^ e = -(-1) ^ d) :
    F.parityPart P d X = 0 := signPart_ne (σ := F.reflectTotal P) h he

/-- Every element is the sum of its two parts. -/
theorem parityPart_add (X : In F.odd H ⊗[ℂ] R) :
    F.parityPart P d X + F.parityPart P (d + 1) X = X := signPart_add X

/-- **To prove a statement for all elements** it is enough to prove it for the elements with a total
parity `d + k`, if it is preserved by sums. -/
theorem homogeneous_induction (d : ℕ) {p : In F.odd H ⊗[ℂ] R → Prop}
    (h : ∀ (k : ℕ) X, F.homogeneous P (d + k) X → p X) (add : ∀ X Y, p X → p Y → p (X + Y))
    (X : In F.odd H ⊗[ℂ] R) : p X := by
  rw [← F.parityPart_add (P := P) (d := d) X]
  exact add _ _ (h 0 _ (parityPart_homogeneous X)) (h 1 _ (parityPart_homogeneous X))

/-- **Two linear maps are equal**, if they are equal on the elements with a total parity `d + k`. -/
theorem homogeneous_ext (d : ℕ) {W : Type*} [AddCommGroup W] [Module ℂ W]
    {A B : In F.odd H ⊗[ℂ] R →ₗ[ℂ] W}
    (h : ∀ (k : ℕ) X, F.homogeneous P (d + k) X → A X = B X) : A = B :=
  LinearMap.ext fun X => homogeneous_induction (P := P) (p := fun X => A X = B X) d h
    (fun X Y h h' => (map_add A X Y).trans ((congrArg₂ (· + ·) h h').trans (map_add B X Y).symm)) X

/-! ### The coupling `X ξ` -/

variable (F) in
/-- **The coupling `X ξ`** for an infinitesimal parameter `ξ` of the parity `k`. It is linear in
`X`. For an element `X` which does not have the total parity `H+T+k` its part with this parity is
taken. -/
def multiple {ξ : R} (hξ : P.IsInfinitesimal k ξ) : In F.odd H ⊗[ℂ] R →ₗ[ℂ] F.SpaceAt P (H+T) :=
  LinearMap.codRestrict _ (Pairing.rightMul _ ξ ∘ₗ F.parityPart P (H+T+k)) fun X => by
    have h := (parityPart_homogeneous (F := F) (P := P) (d := H+T+k) X).rightMul_mem hξ.small
      hξ.parity
    rwa [couplings, show (-1 : ℂ) ^ (H+T+k+k) = (-1) ^ (H+T) by
      rw [pow_add, pow_add, mul_assoc, negOne_sq, mul_one]] at h

variable {ξ : R} (hξ : P.IsInfinitesimal k ξ)

theorem multiple_val (hX : F.homogeneous P (H+T+k) X) :
    (F.multiple hξ X).val = Pairing.rightMul _ ξ X := congrArg (Pairing.rightMul _ ξ) hX.part

/-- The coupling `X ξ` is zero for the elements `X` of the other parity. -/
theorem multiple_ne (hX : F.homogeneous P (H+T+e) X) (he : (-1 : ℂ) ^ e = -(-1) ^ k) :
    F.multiple hξ X = 0 := by
  refine Subtype.ext ((congrArg (Pairing.rightMul _ ξ) (hX.part_ne ?_)).trans (map_zero _))
  rw [pow_add, he, pow_add _ (H+T) k, mul_neg]

/-- The coupling `X ξ` has coefficients in every ideal which contains `ξ`. -/
theorem multiple_mem {I : Ideal R} (hI : ξ ∈ I) (X : In F.odd H ⊗[ℂ] R) :
    (F.multiple hξ X).val ∈ couplings P.parity F.odd H I (H+T) := by
  have h := (parityPart_homogeneous (F := F) (P := P) (d := H+T+k) X).rightMul_mem hI hξ.parity
  rwa [couplings, show (-1 : ℂ) ^ (H+T+k+k) = (-1) ^ (H+T) by
    rw [pow_add, pow_add, mul_assoc, negOne_sq, mul_one]] at h

end Operator.PairingData

end HTProof.Pairing
end
