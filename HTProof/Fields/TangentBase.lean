module

public import HTProof.Fields.EtaNatural
public import HTProof.Fields.EtaNilpotent
public import HTProof.Fields.TangentIdeal

/-!
# The eta value under the odd shift of D1

Layer D, D5. Reduction gives the constant coefficient by naturality,
and D1 gives the linear coefficient. Together these say that the
odd shift along eta leaves its value unchanged.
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


variable {d : ℕ}

def over (x : G.SpaceAt P d) : G.SpaceAt P.extend d :=
  G.mapCoupling P P.extend (base P.parity)
    (fun r hr => show body P.parity (base P.parity r) ∈ P.ideal by rwa [body_base])
    (parity_base P.parity) x

def under (P : Parameters R) (x : G.SpaceAt P.extend d) : G.SpaceAt P d :=
  G.mapCoupling P.extend P (reduce P.parity) (fun _ h => h) (fun x => (body_parity P.parity x).symm) x

theorem over_val (x : G.SpaceAt P d) :
    (G.over x).val = (base P.parity).toLinearMap.lTensor _ x.val := rfl

theorem under_val (x : G.SpaceAt P.extend d) :
    (G.under P x).val = (body P.parity).lTensor _ x.val := rfl

theorem eta_over (g : G.SpaceAt P (H+T)) :
    G.eta hd hG P.extend (G.over g) = G.over (G.eta hd hG P g) :=
  (G.eta_natural hd hG P P.extend (base P.parity)
    (fun r hr => show body P.parity (base P.parity r) ∈ P.ideal by rwa [body_base])
    (parity_base P.parity) rfl g).symm

theorem eta_under (x : G.SpaceAt P.extend (H+T)) :
    G.under P (G.eta hd hG P.extend x) = G.eta hd hG P (G.under P x) :=
  G.eta_natural hd hG P.extend P (reduce P.parity) (fun _ h => h)
    (fun x => (body_parity P.parity x).symm) (body_base _ _) x

theorem over_zero : G.over (0 : G.SpaceAt P d) = 0 := by
  apply Subtype.ext
  rw [over_val,Submodule.coe_zero,map_zero,Submodule.coe_zero]

theorem moveTheta_val (x : G.SpaceAt P d) :
    G.moveTheta P x.val = (-1 : ℂ)^d • (mark P.parity).lTensor _ x.val := by
  have hm (y : In G.odd H ⊗[ℂ] R) :
      G.moveTheta P y = (mark P.parity).lTensor _
        (TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap y) := by
    induction y using TensorProduct.inductionOn with
    | tmul v r =>
      rw [moveTheta,TensorProduct.map_tmul,TensorProduct.map_tmul,LinearMap.lTensor_tmul]
      apply congrArg (fun t => reflectIn G.odd H v ⊗ₜ[ℂ] t)
      change gen P.parity * base P.parity r = mark P.parity (P.parity r)
      apply ext_pair P.parity
      · rw [body_mul,body_mark,← pair_gen,body_pair,zero_mul]
      · rw [coeff_mul,coeff_mark,← pair_gen,body_pair,coeff_pair,body_base,
          zero_mul,one_mul,zero_add]
    | add a b ha hb => rw [map_add,ha,hb,map_add,map_add]
  have h : TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap x.val =
      (-1 : ℂ)^d • x.val := sub_eq_zero.mp x.prop.2
  rw [hm,h,map_smul]

theorem reduce_perturbation (x : G.SpaceAt P d) (y : In G.odd H ⊗[ℂ] R) :
    (body P.parity).lTensor _ ((G.over x).val + (mark P.parity).lTensor _ y) = x.val := by
  rw [over_val,map_add]
  have h₁ (v : In G.odd H ⊗[ℂ] R) :
      (body P.parity).lTensor _ ((base P.parity).toLinearMap.lTensor _ v) = v := by
    induction v using TensorProduct.inductionOn with
    | tmul a r =>
      rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,body_base]
    | add a b ha hb => rw [map_add,map_add,ha,hb]
  rw [h₁]
  suffices (body P.parity).lTensor _ ((mark P.parity).lTensor _ y) = 0 by rw [this,add_zero]
  induction y using TensorProduct.inductionOn with
  | tmul a r => rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,body_mark,TensorProduct.tmul_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,zero_add]

theorem eta_shift (g : G.SpaceAt P (H+T)) :
    G.eta hd hG P.extend (G.shiftCoupling P g (G.eta hd hG P g)) =
      G.over (G.eta hd hG P g) := by
  have hh : G.under P (G.shiftCoupling P g (G.eta hd hG P g)) = g := by
    apply Subtype.ext
    change (body P.parity).lTensor _ ((G.over g).val + G.moveTheta P (G.eta hd hG P g).val) = _
    rw [moveTheta_val,← map_smul,reduce_perturbation]
  have hb := G.eta_under hd hG (G.shiftCoupling P g (G.eta hd hG P g))
  rw [hh] at hb
  apply Subtype.ext
  have he := G.eta_square hd hG P g
  unfold variation at he
  refine (split_tensor P.parity _).symm.trans ?_
  rw [he,map_zero,add_zero,← under_val,hb,over_val]

end Operator.PairingData

end HTProof.Pairing
end
