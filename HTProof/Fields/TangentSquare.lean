module

public import HTProof.Fields.EvenParameter
public import HTProof.Fields.OppositePart

/-!
# Square of the linear part at a zero

Layer D, D5. D1 already shows that the opposite part kills the
image of the first. For the reverse composite, mark twice. This
agrees with multiplying by the even product of the two generators,
which commutes with the linear part by the affine identity.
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

theorem linearPart_even (r : R) (hr : P.parity r = r)
    (x y : G.Direction J (H+T)) (hy : y.val = (LinearMap.mulLeft ℂ r).lTensor _ x.val) :
    (G.linearPart hd hG g J y).val =
      (LinearMap.mulLeft ℂ r).lTensor _ (G.linearPart hd hG g J x).val := by
  have h := (G.eta_affine hd hG J g g (G.perturb g J x) (G.perturb g J y)
    (by simp) (by rw [perturb_sub]; exact x.prop) r (P.commute_even hr) hr
    (by rw [perturb_sub,← hy]; rfl)).2
  rw [linearPart_val,linearPart_val,h,add_sub_cancel_left]

def twice (d : ℕ) : G.Direction J d →ₗ[ℂ] G.Direction J.lift.lift d :=
  (G.markDir J.lift _ _ (flip_prev d)).comp (G.markDir J _ _ (flip_next d))

theorem twice_val {d : ℕ} (x : G.Direction J d) :
    (G.twice J d x).val = (mark P.extend.parity).lTensor _ ((mark P.parity).lTensor _ x.val) :=
  rfl

theorem twice_injective (d : ℕ) : Function.Injective (G.twice J d) :=
  (G.markDir_injective J.lift (flip_prev d)).comp (G.markDir_injective J (flip_next d))

theorem twice_linearPart (x : G.Direction J (H+T)) :
    G.linearPart hd hG (G.over (G.over g)) J.lift.lift (G.twice J _ x) =
      G.twice J _ (G.linearPart hd hG g J x) := by
  apply Subtype.ext
  rw [G.linearPart_even hd hG _ _ P.dual P.dual_even (G.liftDir J.lift _ (G.liftDir J _ x))]
  · rw [over_linearPart,over_linearPart,liftDir_val,liftDir_val,P.dual_tensor,twice_val]
  · rw [twice_val,liftDir_val,liftDir_val,P.dual_tensor]

theorem linear_opposite_zero (hg : G.eta hd hG P g = 0) (x : G.Direction J (H+T+1)) :
    G.linearPart hd hG g J (G.oppositePart hd hG g J x) = 0 := by
  apply G.twice_injective J (H+T+1)
  rw [map_zero,← twice_linearPart,twice,LinearMap.comp_apply,mark_oppositePart]
  exact G.marked_image_zero hd hG (G.over g) J.lift (by rw [eta_over,hg,over_zero]) _

/-- Both parities of the infinitesimal differential. -/
def tangentDifferential :
    Module.End ℂ (G.Direction J (H+T) × G.Direction J (H+T+1)) :=
  ((G.oppositePart hd hG g J).comp (LinearMap.snd ℂ _ _)).prod
    ((G.linearPart hd hG g J).comp (LinearMap.fst ℂ _ _))

theorem tangentDifferential_sq (hg : G.eta hd hG P g = 0) :
    (G.tangentDifferential hd hG g J)^2 = 0 := by
  rw [sq]
  apply LinearMap.ext
  rintro ⟨x,y⟩
  exact Prod.ext (G.opposite_linear_zero hd hG g J hg x)
    (G.linear_opposite_zero hd hG g J hg y)

end Operator.PairingData

end HTProof.Pairing
end
