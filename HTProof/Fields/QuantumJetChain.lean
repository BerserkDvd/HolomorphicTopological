module

public import HTProof.Fields.QuantumJet
public import HTProof.Fields.TangentSquare

/-!
# D5. The first jet intertwines the two differentials

The last odd coefficient in the flow differentiates a natural function.
At an MC point its first jet in a square-zero direction equals the jet of
the original function along the tangent differential. For the second
parity the two generators combine into an even dual number.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Quantum

open scoped Classical
set_option maxHeartbeats 1000000

open OddExtension Operator Operator.PairingData TensorProduct Infinitesimals

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}
variable {ι : Type} {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H+T)
  (hG : G.fields.Compatible)

variable (g : G.SpaceAt P (H+T)) (J : Infinitesimals P) (F : Family G)

theorem at_over :
    atPoint P.extend (G.over g) F = base P.parity (atPoint P g F) :=
  (natural F (inclusion P) g).symm

theorem jet_lift (x : G.Direction J (H+T)) :
    jet G (G.over g) J.lift F (G.liftDir J _ x) = base P.parity (jet G g J F x) := by
  rw [jet_apply,← over_perturb,at_over,at_over,jet_apply,map_sub]

theorem jet_twice (x : G.Direction J (H+T)) :
    jet G (G.over (G.over g)) J.lift.lift F (G.twice J _ x) =
      mark P.extend.parity (mark P.parity (jet G g J F x)) := by
  rw [jet_even G _ _ F P.dual P.dual_even (G.liftDir J.lift _ (G.liftDir J _ x))]
  · rw [jet_lift,jet_lift,P.dual_base]
  · rw [twice_val,liftDir_val,liftDir_val,P.dual_tensor]

def oppositeJet : G.Direction J (H+T+1) →ₗ[ℂ] R :=
  (coeff P.parity).comp ((jet G (G.over g) J.lift F).comp (G.markDir J _ _ (flip_prev _)))

theorem oppositeJet_apply (x : G.Direction J (H+T+1)) :
    oppositeJet G g J F x =
      coeff P.parity (jet G (G.over g) J.lift F (G.markDir J _ _ (flip_prev _) x)) := rfl

variable (hg : G.eta hd hG P g = 0)
include hg

theorem flow_perturb (x : G.Direction J (H+T)) :
    flow P G hd hG (G.perturb g J x) =
      G.perturb (G.over g) J.lift (G.liftDir J _ x +
        (-1 : ℂ)^(H+T+1) • G.markDir J _ _ (flip_prev _) (G.linearPart hd hG g J x)) := by
  apply Subtype.ext
  rw [flow_val,← over_val,over_perturb]
  simp only [perturb,Submodule.coe_add,Submodule.coe_smul,markDir_val,
    G.linearPart_at_zero hd hG g J hg,add_assoc]

theorem jet_right (x : G.Direction J (H+T)) :
    jet G g J (rightD G hd hG F) x =
      oppositeJet G g J F (G.linearPart hd hG g J x) := by
  have hf : flow P G hd hG g = G.over g := by
    apply Subtype.ext
    rw [flow_val,hg,Submodule.coe_zero,map_zero,smul_zero,add_zero,over_val]
  rw [jet_apply,at_rightD,at_rightD,hf,← smul_sub,← map_sub,
    flow_perturb G hd hG g J hg,← jet_apply,map_add,map_smul,jet_lift,map_add,
    coeff_base,zero_add,map_smul,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  rfl

theorem oppositeJet_right (x : G.Direction J (H+T+1)) :
    oppositeJet G g J (rightD G hd hG F) x =
      jet G g J F (G.oppositePart hd hG g J x) := by
  have hg' : G.eta hd hG P.extend (G.over g) = 0 := by rw [eta_over,hg,over_zero]
  rw [oppositeJet_apply,jet_right G hd hG _ _ F hg',← mark_oppositePart,
    oppositeJet_apply]
  change coeff P.parity (coeff P.extend.parity
    (jet G (G.over (G.over g)) J.lift.lift F (G.twice J _ _))) = _
  rw [jet_twice,coeff_mark,coeff_mark]

end HTProof.Pairing.Quantum
end
