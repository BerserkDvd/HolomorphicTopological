module

public import HTProof.Fields.TangentSquare

/-!
# All interactions as fresh directions

Layer D, D5. Send an interaction with coefficients to its right multiple
by θ and separate the two parity eigenspaces. The inverse adds the
components and extracts the coefficient. This gives the full tensor
product, without restricting the coefficients to the old nilpotent
ideal.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator TensorProduct
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

open OddExtension

namespace Operator.PairingData

open JetWord

variable {ι β : Type} {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H+T)
  (hG : G.fields.Compatible)


open Infinitesimals

theorem fresh_body {d : ℕ} (x : G.Direction (fresh P) d) :
    (body P.parity).lTensor _ x.val = 0 := by
  obtain ⟨y,hy⟩ := x.prop.1
  rw [← hy]
  clear hy
  induction y using TensorProduct.inductionOn with
  | tmul v r =>
    have h : body P.parity r.val = 0 := Ideal.mem_bot.mp r.prop
    rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul]
    exact (congrArg (v ⊗ₜ[ℂ] ·) h).trans (TensorProduct.tmul_zero _ _)
  | add a b ha hb => rw [map_add,map_add,ha,hb,zero_add]

theorem fresh_split {d : ℕ} (x : G.Direction (fresh P) d) :
    (mark P.parity).lTensor _ ((coeff P.parity).lTensor _ x.val) = x.val := by
  have h := split_tensor P.parity x.val
  rwa [G.fresh_body x,map_zero,zero_add] at h

variable (P : Parameters R)

/-- Projection to total parity d after multiplication by θ on the right. -/
def freshComponent (d : ℕ) : In G.odd H ⊗[ℂ] R →ₗ[ℂ] G.Direction (fresh P) d :=
  ((2 : ℂ)⁻¹ • ((G.paritySum P.extend.parity d).comp
    ((mark P.parity).lTensor _))).codRestrict _ (by
    intro x
    rw [LinearMap.smul_apply,LinearMap.comp_apply]
    apply Submodule.smul_mem
    apply G.presented_mem
    induction x using TensorProduct.inductionOn with
    | tmul y r =>
      rw [LinearMap.lTensor_tmul]
      exact G.paritySum_class _ _ _ P.extend.invol (fresh P).stable _ _
        (show body P.parity (mark P.parity r) ∈ (⊥ : Ideal R) by rw [body_mark]; exact zero_mem _)
    | add a b ha hb =>
      rw [map_add,map_add]
      exact G.presented_add _ _ _ ha hb)

theorem component_val (d : ℕ) (x : In G.odd H ⊗[ℂ] R) :
    (G.freshComponent P d x).val =
      (2 : ℂ)⁻¹ • G.paritySum P.extend.parity d ((mark P.parity).lTensor _ x) := rfl

theorem component_sum (d : ℕ) (x : In G.odd H ⊗[ℂ] R) :
    (G.freshComponent P d x).val + (G.freshComponent P (d+1) x).val =
      (mark P.parity).lTensor _ x := by
  rw [component_val,component_val,← smul_add]
  simp only [paritySum,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
    pow_succ,mul_neg_one,neg_smul]
  rw [add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem component_coeff {d e : ℕ} (x : G.Direction (fresh P) d) :
    (G.freshComponent P e ((coeff P.parity).lTensor _ x.val)).val =
      (2 : ℂ)⁻¹ • (x.val + ((-1 : ℂ)^e * (-1 : ℂ)^d) • x.val) := by
  have h : TensorProduct.map (reflectIn G.odd H) P.extend.parity.toLinearMap x.val =
      (-1 : ℂ)^d • x.val := sub_eq_zero.mp x.prop.2
  rw [component_val,G.fresh_split,paritySum,LinearMap.add_apply,LinearMap.id_apply,
    LinearMap.smul_apply,h,smul_smul]

abbrev FreshPair (d : ℕ) := G.Direction (fresh P) d × G.Direction (fresh P) (d+1)

def freshEquiv (d : ℕ) : (In G.odd H ⊗[ℂ] R) ≃ₗ[ℂ] G.FreshPair P d where
  toLinearMap := (G.freshComponent P d).prod (G.freshComponent P (d+1))
  invFun z := (coeff P.parity).lTensor _ (z.1.val + z.2.val)
  left_inv x := by
    change (coeff P.parity).lTensor _ ((G.freshComponent P d x).val +
      (G.freshComponent P (d+1) x).val) = x
    rw [component_sum,coeff_mark_tensor]
  right_inv := by
    rintro ⟨x,y⟩
    have h : (-1 : ℂ)^d * (-1 : ℂ)^(d+1) = -1 := by
      rw [pow_succ,← mul_assoc,negOne_sq,one_mul]
    have h' : (-1 : ℂ)^(d+1) * (-1 : ℂ)^d = -1 := (mul_comm _ _).trans h
    change (G.freshComponent P d ((coeff P.parity).lTensor _ (x.val+y.val)),
      G.freshComponent P (d+1) ((coeff P.parity).lTensor _ (x.val+y.val))) = (x,y)
    have hn (v : In G.odd H ⊗[ℂ] Ext P.parity) : v + (-1 : ℂ) • v = 0 := by
      rw [neg_one_smul ℂ v,add_neg_cancel]
    apply Prod.ext <;> apply Subtype.ext <;>
      simp only [map_add,Submodule.coe_add,component_coeff,
        h,h',negOne_sq,one_smul,hn,smul_zero,add_zero,zero_add,
        ← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

end Operator.PairingData

end HTProof.Pairing
end
