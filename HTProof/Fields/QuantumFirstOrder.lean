module

public import HTProof.Fields.Differential
public import HTProof.Fields.QuantumJetChain

/-!
# Interactions as derivatives of the natural functions of the couplings

Layer D, for statement D5 of `SPEC.md`, section 5. An interaction `a` with coefficients in the
parameters is a direction in the space of the couplings. It acts on a natural function `F` by the
term of first order of `F` at the coupling `g` in this direction (`insertion`). For the two parities
of `a` this is the coefficient of one new odd parameter or of the product of two such parameters
(`firstOrder`).

Let `g` be a zero of eta, and let `d` be the differential on interactions, the linear part of eta at
`g`. The value of `d a` on `F` is the value of `a` on the derivative of `F` along eta
(`insertion_right`). Here `d` acts on interactions, that is, on operators modulo total derivatives,
and not on local operators at a point.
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

/-- The term of first order of the natural function `F` at `g`, as a linear function on all
interactions with coefficients in the parameters. -/
def firstOrder (g : G.SpaceAt P (H+T)) (F : Family G) :
    In G.odd H ⊗[ℂ] R →ₗ[ℂ] R :=
  (coeff P.parity).comp (((jet G (G.over g) (fresh P) F).coprod
    (oppositeJet G (G.over g) (fresh P) F)).comp (G.freshEquiv P (H+T)).toLinearMap)

variable (a : In G.odd H ⊗[ℂ] R)

/-- The term of first order in the direction `a` is the coefficient of a new odd parameter `θ` in
the sum of the first orders along the products of `θ` with the parts of `a` of the two parities. -/
theorem firstOrder_apply :
    firstOrder G g F a = coeff P.parity
      (jet G (G.over g) (fresh P) F (G.freshEquiv P (H+T) a).1 +
       oppositeJet G (G.over g) (fresh P) F (G.freshEquiv P (H+T) a).2) := rfl

/-- The first order of the function `c F`, for a number `c`, is `c` times that of `F`. -/
theorem jet_smul (c : ℂ) (x : G.Direction J (H+T)) :
    jet G g J (c • F) x = c • jet G g J F x := by
  rw [jet_apply,jet_apply,map_smul,map_smul,smul_sub]

/-- Along perturbations of the opposite parity the first order of the function `c F`, for a number
`c`, is `c` times that of `F`. -/
theorem oppositeJet_smul (c : ℂ) (x : G.Direction J (H+T+1)) :
    oppositeJet G g J (c • F) x = c • oppositeJet G g J F x := by
  rw [oppositeJet_apply,oppositeJet_apply,jet_smul,map_smul]

/-- **An interaction `a` as a linear functional on the natural functions**: the term of first order
at `g` in the direction `a`. -/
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

/-- The value of `insertion` is `firstOrder`. -/
theorem insertion_apply : insertion G g a F = firstOrder G g F a := rfl

/-- **The differential on interactions is dual to the derivative along eta**: at a zero `g` the
value of `a` on the derivative of `F` along eta is the value of `d a` on `F`. -/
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
