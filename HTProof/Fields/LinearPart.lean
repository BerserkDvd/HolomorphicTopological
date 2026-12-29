module

public import HTProof.Fields.EtaIncrement

/-!
# The linear part of the vector field for perturbations of first order

Layer D, for statement D5 of `SPEC.md`, section 5. Let `J` be an ideal of the parameters with the
square zero. For perturbations `x` of a coupling `g` with coefficients in `J` the change `η(g + x) -
η(g)` is linear in `x`, and it has coefficients in `J` and the opposite parity
(`PairingData.linearPart`). If `η(g) = 0`, this is the differential of `Differential.lean`. Its
kernel is compared with the solutions of `η(g + x) = 0` in `DualConsistency.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator TensorProduct
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

namespace Operator.PairingData

open JetWord

variable {ι β : Type} {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H+T)
  (hG : G.fields.Compatible)

variable (g : G.SpaceAt P (H+T)) (J : Infinitesimals P)

def perturb (x : G.Direction J (H+T)) : G.SpaceAt P (H+T) :=
  ⟨g.val + x.val,add_mem g.prop (couplings_mono _ _ _ _ J.le x.prop)⟩

theorem perturb_sub (x : G.Direction J (H+T)) : (G.perturb g J x).val - g.val = x.val :=
  add_sub_cancel_left _ _

theorem change_mem (x : G.Direction J (H+T)) :
    (G.eta hd hG P (G.perturb g J x)).val - (G.eta hd hG P g).val ∈
      couplings P.parity G.odd H J.ideal (H+T+1) := by
  have hx := (G.perturb_sub g J x).symm ▸ x.prop
  exact (G.eta_affine hd hG J g (G.perturb g J x) g (G.perturb g J x)
    hx (by simp) 1 (fun _ => Commute.one_left _) (map_one _) (by simp)).1

/-- A complex number as an element of the algebra of coefficients. -/
theorem scalar_apply (c : ℂ) (x : In G.odd H ⊗[ℂ] R) :
    (LinearMap.mulLeft ℂ (algebraMap ℂ R c)).lTensor _ x = c • x := by
  induction x using TensorProduct.inductionOn with
  | tmul v r =>
    rw [LinearMap.lTensor_tmul,LinearMap.mulLeft_apply,← Algebra.smul_def,
      TensorProduct.tmul_smul]
  | add x y hx hy => rw [map_add,hx,hy,smul_add]

/-- The exact increment on a square-zero ideal, linear even away from a zero. -/
def linearPart : G.Direction J (H+T) →ₗ[ℂ] G.Direction J (H+T+1) where
  toFun x := ⟨_,G.change_mem hd hG g J x⟩
  map_add' x y := by
    have he := (G.eta_affine hd hG J g (G.perturb g J x) (G.perturb g J y)
      (G.perturb g J (x+y)) (by rw [perturb_sub]; exact x.prop)
      (by rw [perturb_sub]; exact y.prop) 1 (fun _ => Commute.one_left _) (map_one _)
      (by rw [perturb_sub]; simp [perturb,add_assoc])).2
    apply Subtype.ext
    simp only [Submodule.coe_add]
    rw [he]
    simp only [LinearMap.mulLeft_one,LinearMap.lTensor_id,LinearMap.id_apply]
    abel
  map_smul' c x := by
    have he := (G.eta_affine hd hG J g g (G.perturb g J x) (G.perturb g J (c • x))
      (by simp) (by rw [perturb_sub]; exact x.prop) (algebraMap ℂ R c)
      (Algebra.commutes c) (P.parity.commutes _)
      (by rw [perturb_sub,scalar_apply]; rfl)).2
    apply Subtype.ext
    simp only [Submodule.coe_smul,RingHom.id_apply]
    rw [he,scalar_apply,add_sub_cancel_left]

theorem linearPart_val (x : G.Direction J (H+T)) :
    (G.linearPart hd hG g J x).val =
      (G.eta hd hG P (G.perturb g J x)).val - (G.eta hd hG P g).val := rfl

theorem linearPart_at_zero (hg : G.eta hd hG P g = 0) (x : G.Direction J (H+T)) :
    (G.linearPart hd hG g J x).val = (G.eta hd hG P (G.perturb g J x)).val := by
  rw [linearPart_val,hg,Submodule.coe_zero,sub_zero]

end Operator.PairingData

end HTProof.Pairing
end
