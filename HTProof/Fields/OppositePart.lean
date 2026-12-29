module

public import HTProof.Fields.LinearPart
public import HTProof.Fields.TangentBase
public import HTProof.Fields.TangentParity

/-!
# The opposite-parity linear part

Layer D, D5. Multiply a direction by a new odd generator on the
right. The linear part over the extension on this input has zero
body, so the right coefficient recovers its entire value. At a zero
of eta, D1 forces this map to kill the image of the first map.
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


variable (g : G.SpaceAt P (H+T)) (J : Infinitesimals P)

def oppositePart : G.Direction J (H+T+1) →ₗ[ℂ] G.Direction J (H+T) :=
  (G.takeDir J _ _ (flip_prev _)).comp
    ((G.linearPart hd hG (G.over g) J.lift).comp (G.markDir J _ _ (flip_prev _)))

theorem markDir_val {d e : ℕ} (he : -(-1 : ℂ)^d = (-1 : ℂ)^e) (x : G.Direction J d) :
    (G.markDir J d e he x).val = (mark P.parity).lTensor _ x.val := rfl

theorem liftDir_val {d : ℕ} (x : G.Direction J d) :
    (G.liftDir J d x).val = (base P.parity).toLinearMap.lTensor _ x.val := rfl

theorem over_perturb (x : G.Direction J (H+T)) :
    G.over (G.perturb g J x) = G.perturb (G.over g) J.lift (G.liftDir J _ x) := by
  apply Subtype.ext
  rw [over_val,perturb,map_add]
  rfl

theorem over_linearPart (x : G.Direction J (H+T)) :
    G.linearPart hd hG (G.over g) J.lift (G.liftDir J _ x) =
      G.liftDir J _ (G.linearPart hd hG g J x) := by
  apply Subtype.ext
  rw [linearPart_val,← over_perturb,eta_over,eta_over,over_val,over_val,
    liftDir_val,linearPart_val,map_sub]

theorem mark_oppositePart (x : G.Direction J (H+T+1)) :
    G.markDir J _ _ (flip_next _) (G.oppositePart hd hG g J x) =
      G.linearPart hd hG (G.over g) J.lift (G.markDir J _ _ (flip_prev _) x) := by
  let y := G.markDir J _ _ (flip_prev _) x
  let z := G.linearPart hd hG (G.over g) J.lift y
  have hy : G.under P (G.perturb (G.over g) J.lift y) = g := by
    apply Subtype.ext
    exact G.reduce_perturbation g x.val
  have h0 : G.under P (G.over g) = g := by
    apply Subtype.ext
    rw [under_val]
    simpa only [map_zero,add_zero] using G.reduce_perturbation g 0
  have hb : (body P.parity).lTensor _ z.val = 0 := by
    unfold z
    rw [linearPart_val,map_sub,← under_val,← under_val,
      eta_under,eta_under,hy,h0,sub_self]
  apply Subtype.ext
  have hh := split_tensor P.parity z.val
  rw [hb,map_zero,zero_add] at hh
  exact hh

theorem marked_image_zero (hg : G.eta hd hG P g = 0) (x : G.Direction J (H+T)) :
    G.linearPart hd hG (G.over g) J.lift
      (G.markDir J _ _ (flip_prev _) (G.linearPart hd hG g J x)) = 0 := by
  let a := G.liftDir J _ x
  let b := G.markDir J _ _ (flip_prev _) (G.linearPart hd hG g J x)
  let s := (-1 : ℂ)^(H+T+1)
  have hs : s ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hz : G.perturb (G.over g) J.lift (a + s • b) =
      G.shiftCoupling P (G.perturb g J x) (G.eta hd hG P (G.perturb g J x)) := by
    apply Subtype.ext
    change (G.over g).val + (a.val + s • b.val) =
      (G.over (G.perturb g J x)).val + G.moveTheta P (G.eta hd hG P (G.perturb g J x)).val
    rw [← add_assoc,over_perturb,moveTheta_val]
    have hb : b.val = (mark P.parity).lTensor _ (G.eta hd hG P (G.perturb g J x)).val := by
      unfold b
      rw [markDir_val,G.linearPart_at_zero hd hG g J hg]
    rw [hb]
    rfl
  have he : G.linearPart hd hG (G.over g) J.lift (a+s • b) =
      G.linearPart hd hG (G.over g) J.lift a := by
    apply Subtype.ext
    rw [linearPart_val,linearPart_val,hz,eta_shift]
    change _ = (G.eta hd hG P.extend (G.perturb (G.over g) J.lift (G.liftDir J _ x))).val - _
    rw [← over_perturb,eta_over,eta_over]
  rw [map_add,map_smul,add_eq_left] at he
  exact (smul_eq_zero.mp he).resolve_left hs

theorem opposite_linear_zero (hg : G.eta hd hG P g = 0) (x : G.Direction J (H+T)) :
    G.oppositePart hd hG g J (G.linearPart hd hG g J x) = 0 := by
  rw [oppositePart,LinearMap.comp_apply,LinearMap.comp_apply,
    G.marked_image_zero hd hG g J hg,map_zero]

end Operator.PairingData

end HTProof.Pairing
end
