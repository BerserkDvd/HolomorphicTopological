module

public import HTProof.Fields.Differential
public import HTProof.Fields.QuantumJetChain

/-!
# D5. Interactions as first-order evaluations

An interaction with coefficients is a direction in the space of
couplings. It acts on a natural function by the first-order term of the
function at the given coupling (`insertion`). At a zero of eta let `d`
be the linear part of eta, the differential on interactions. The value
of `d a` on a function is the value of `a` on the derivative of the
function along eta (`insertion_right`). This is not the BRST
differential on local operators at a point. The components of parity
`H+T+1` and `H+T` are the coefficients of one and two consecutive odd
generators, respectively.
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

def firstOrder (g : G.SpaceAt P (H+T)) (F : Family G) :
    In G.odd H ⊗[ℂ] R →ₗ[ℂ] R :=
  (coeff P.parity).comp (((jet G (G.over g) (fresh P) F).coprod
    (oppositeJet G (G.over g) (fresh P) F)).comp (G.freshEquiv P (H+T)).toLinearMap)

variable (a : In G.odd H ⊗[ℂ] R)

theorem firstOrder_apply :
    firstOrder G g F a = coeff P.parity
      (jet G (G.over g) (fresh P) F (G.freshEquiv P (H+T) a).1 +
       oppositeJet G (G.over g) (fresh P) F (G.freshEquiv P (H+T) a).2) := rfl

theorem jet_smul (c : ℂ) (x : G.Direction J (H+T)) :
    jet G g J (c • F) x = c • jet G g J F x := by
  rw [jet_apply,jet_apply,map_smul,map_smul,smul_sub]

theorem oppositeJet_smul (c : ℂ) (x : G.Direction J (H+T+1)) :
    oppositeJet G g J (c • F) x = c • oppositeJet G g J F x := by
  rw [oppositeJet_apply,oppositeJet_apply,jet_smul,map_smul]

def insertion : (In G.odd H ⊗[ℂ] R) →ₗ[ℂ] Family G →ₗ[ℂ] R where
  toFun a := {
    toFun F := firstOrder G g F a
    map_add' F K := by
      simp only [firstOrder_apply,oppositeJet_apply,jet_apply,map_add,add_sub_add_comm,map_sub]
      abel
    map_smul' c F := by
      rw [firstOrder_apply,firstOrder_apply,jet_smul,oppositeJet_smul,← smul_add,map_smul]
      rfl }
  map_add' a b := LinearMap.ext fun F => map_add (firstOrder G g F) a b
  map_smul' c a := LinearMap.ext fun F => map_smul (firstOrder G g F) c a

theorem insertion_apply : insertion G g a F = firstOrder G g F a := rfl

theorem insertion_right (hg : G.eta hd hG P g = 0) :
    insertion G g a (rightD G hd hG F) = insertion G g (G.differential hd hG g a) F := by
  have ho : G.eta hd hG P.extend (G.over g) = 0 := by rw [eta_over,hg,over_zero]
  have hd' : G.freshEquiv P (H+T) (G.differential hd hG g a) =
      G.tangentDifferential hd hG (G.over g) (fresh P) (G.freshEquiv P (H+T) a) :=
    (G.freshEquiv P (H+T)).apply_symm_apply _
  rw [insertion_apply,insertion_apply,firstOrder_apply,firstOrder_apply,
    jet_right G hd hG _ _ F ho,oppositeJet_right G hd hG _ _ F ho,hd',add_comm]
  rfl

end HTProof.Pairing.Quantum
end
