module

public import HTProof.Fields.Infinitesimals

/-!
# Perturbations of first order and a new odd parameter

Layer F, for statement D5 of `SPEC.md`: the algebra of the parameters. Let `J` be an ideal of `R`
with the square zero. In the algebra `R[θ]` with a new odd parameter the ideals `J + J θ`
(`Infinitesimals.lift`) and `R θ` (`Infinitesimals.fresh`) have the square zero too. The map `mark`
takes `x` to `x θ`. Every element with coefficients in `R[θ]` is the sum of its part without `θ` and
of the product of its coefficient of `θ` with `θ` (`split_tensor`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator TensorProduct
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

open OddExtension

namespace Infinitesimals

variable (J : Infinitesimals P)

/-- The ideal `J + J θ` of `R[θ]`. -/
def liftIdeal : Ideal (Ext P.parity) where
  carrier := {x | body P.parity x ∈ J.ideal ∧ coeff P.parity x ∈ J.ideal}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq,map_add]
    exact ⟨add_mem hx.1 hy.1,add_mem hx.2 hy.2⟩
  smul_mem' := by
    intro x y hy
    change body _ (x*y) ∈ _ ∧ coeff _ (x*y) ∈ _
    rw [body_mul,coeff_mul]
    exact ⟨Ideal.mul_mem_left _ _ hy.1,
      add_mem (Ideal.mul_mem_left _ _ hy.2) (Ideal.mul_mem_left _ _ (J.stable _ hy.1))⟩

/-- The ideal `J + J θ` as an ideal of perturbations of first order. -/
def lift : Infinitesimals P.extend where
  ideal := J.liftIdeal
  le := fun _ h => J.le h.1
  stable := by
    intro x hx
    change body _ (parity P.parity x) ∈ J.ideal ∧ coeff _ (parity P.parity x) ∈ J.ideal
    rw [body_parity,coeff_parity]
    exact ⟨J.stable _ hx.1,neg_mem (J.stable _ hx.2)⟩
  square := by
    intro x hx y hy
    apply ext_pair P.parity
    · rw [body_mul,J.square _ hx.1 _ hy.1,map_zero]
    · rw [coeff_mul,J.square _ hx.1 _ hy.2,J.square _ hx.2 _ (J.stable _ hy.1),zero_add,map_zero]

/-- The ideal `R θ` as an ideal of perturbations of first order. -/
def fresh (P : Parameters R) : Infinitesimals P.extend where
  ideal := extendedIdeal P.parity ⊥
  le := fun _ hx => (bot_le : (⊥ : Ideal R) ≤ P.ideal) hx
  stable := by
    intro x hx
    change body P.parity x ∈ (⊥ : Ideal R) at hx
    change body P.parity (parity P.parity x) ∈ (⊥ : Ideal R)
    rw [body_parity,Ideal.mem_bot.mp hx,map_zero,Ideal.mem_bot]
  square := by
    intro x hx y hy
    change body P.parity x ∈ (⊥ : Ideal R) at hx
    change body P.parity y ∈ (⊥ : Ideal R) at hy
    apply ext_pair P.parity
    · rw [body_mul,Ideal.mem_bot.mp hx,zero_mul,map_zero]
    · rw [coeff_mul,Ideal.mem_bot.mp hx,Ideal.mem_bot.mp hy,map_zero,mul_zero,
        zero_mul,zero_add,map_zero]

end Infinitesimals

namespace OddExtension

variable (τ : R →ₐ[ℂ] R)

/-- The map `x ↦ x θ`. -/
def mark : R →ₗ[ℂ] Ext τ := (LinearMap.mulRight ℂ (gen τ)).comp (base τ).toLinearMap

theorem body_mark (x : R) : body τ (mark τ x) = 0 := by
  change body τ (base τ x * gen τ) = _
  rw [body_mul,← pair_gen,body_pair,mul_zero]

theorem coeff_mark (x : R) : coeff τ (mark τ x) = x := by
  change coeff τ (base τ x * gen τ) = _
  rw [coeff_mul,body_base,coeff_base,← pair_gen,coeff_pair,mul_one,zero_mul,add_zero]

theorem parity_mark (x : R) : parity τ (mark τ x) = -mark τ (τ x) := by
  change parity τ (base τ x * gen τ) = -(base τ (τ x) * gen τ)
  rw [map_mul,parity_base,parity_gen]
  exact mul_neg (base τ (τ x)) (gen τ)

/-- The homomorphism `R[θ] → R` with `θ ↦ 0`. -/
def reduce : Ext τ →ₐ[ℂ] R where
  toFun := body τ
  map_zero' := map_zero _
  map_one' := body_one _
  map_add' := map_add _
  map_mul' := body_mul _
  commutes' c := by rw [← (base τ).commutes,body_base]

variable {M : Type} [AddCommGroup M] [Module ℂ M]

/-- **An element with coefficients in `R[θ]`** is the sum of its part without `θ` and of its
coefficient of `θ`, times `θ`. -/
theorem split_tensor (x : M ⊗[ℂ] Ext τ) :
    (base τ).toLinearMap.lTensor M ((body τ).lTensor M x) +
      (mark τ).lTensor M ((coeff τ).lTensor M x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul v r =>
    simp only [LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,← TensorProduct.tmul_add]
    apply congrArg (v ⊗ₜ[ℂ] ·)
    apply ext_pair τ
    · rw [map_add,body_base,body_mark,add_zero]
    · rw [map_add,coeff_base,coeff_mark,zero_add]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,add_add_add_comm,hx,hy]

/-- The coefficient of `θ` in `x θ` is `x`. -/
theorem coeff_mark_tensor (x : M ⊗[ℂ] R) :
    (coeff τ).lTensor M ((mark τ).lTensor M x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul v r => rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,coeff_mark]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

/-- The coefficient of `θ` commutes with linear maps of the other factor. -/
theorem coeff_rTensor {N : Type} [AddCommGroup N] [Module ℂ N] (l : M →ₗ[ℂ] N)
    (x : M ⊗[ℂ] Ext τ) :
    (coeff τ).lTensor N (l.rTensor _ x) = l.rTensor R ((coeff τ).lTensor M x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

end OddExtension

end HTProof.Pairing
end
