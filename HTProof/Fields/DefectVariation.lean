module

public import HTProof.Fields.DefectOddSum

/-!
# The action of the two couplings and its derivative in odd directions

Layer F, for the statements D2 and D3 of `SPEC.md` with a defect (section 7), for the action of
`DefectOriented.lean`. `atClass` is the action at the scale `L` as a function of the couplings `g`
in the bulk and `δ` on the defect. It can be computed from any presentations (`atClass_eq`).
`variation` is its derivative in the directions `z` and `w` of the other parity: up to a sign, the
coefficient of `θ` in the action at `g + θ z` and `δ + θ w`. If `z` and `w` have coefficients in the
square of the ideal of the parameters, it has three parts (`variation_eq`): the variation of the
action of the bulk theory, the integral of `w` over the defect, and the sum over the graphs with one
vertex which carries `z` or `w`. In the last two parts `w` has the sign `(-1)^(r+s)`.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open Operator Koszul JetWord Graph TensorProduct Function
open scoped Classical
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s n : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)
open OddExtension
variable {z : G.SpaceAt P (h+r+(t+s)+1)}
  {w : (labels G.odd h t r).SpaceAt P (h+t+1)}

/-- **The action at the scale `L`** of the couplings `g` in the bulk and `δ` on the defect. -/
def atClass (P : Parameters R) (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd P h t r)
    (compat : G.fields.Compatible) (codim : 0 < r+s) (L : ℝ) : Response σ R :=
  action φ (Classical.choice (presentation_exists G P _ g))
    (Classical.choice (presentation_exists (labels G.odd h t r) P _ δ)) compat codim L

include B Y hL in
/-- The action `atClass` can be computed from any presentations `B` and `Y` of the couplings. -/
theorem atClass_eq : atClass φ P g δ hG hc L = action φ B Y hG hc L :=
  action_congr φ _ _ hG hc hL B Y

/-- **The derivative of the action** at `g` and `δ` in the directions `z` and `w`: the coefficient
of `θ`, written on the right, of the action at `g + θ z` and `δ + θ w`, times the sign `(-1)^(d+1)`
for the dimension `d` of the bulk. -/
def variation (P : Parameters R) (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd P h t r)
    (compat : G.fields.Compatible) (codim : 0 < r+s)
    (z : G.SpaceAt P (h+r+(t+s)+1)) (w : (labels G.odd h t r).SpaceAt P (h+t+1))
    (L : ℝ) : Response σ R :=
  (-1 : ℂ)^(h+r+(t+s)+1) • (coeff P.parity).lTensor _
    (atClass φ P.extend (G.shiftCoupling P g z) ((labels G.odd h t r).shiftCoupling P δ w)
      compat codim L)

/-- **The three parts of the derivative**, for directions `z` and `w` with coefficients in the
square of the ideal of the parameters. The direction `w` on the defect enters with the sign
`(-1)^(r+s)` of the codimension. -/
theorem variation_eq (hd : 0 < h+r+(t+s))
    (hz : z.val ∈ couplings P.parity G.odd (h+r) (P.ideal^2) (h+r+(t+s)+1))
    (hw : w.val ∈ couplings P.parity (labels G.odd h t r).odd h (P.ideal^2) (h+t+1)) :
    variation φ P g δ hG hc z w L =
      G.actionVariation φ P g hG hd z L +
        (integral G.odd h t r s φ).rTensor R ((-1 : ℂ)^(r+s) • w.val) +
        properValue φ B Y hG hc hL z.val ((-1 : ℂ)^(r+s) • w.val) := by
  obtain ⟨Z,hZ⟩ := deep_presentation z hz
  obtain ⟨W,hW⟩ := deep_presentation w hw
  rw [variation,atClass_eq φ (shift B Z) (shift Y W) hG hc hL,action,
    map_add,map_add,smul_add,smul_add,proper_shift φ B Y hG hc hL Z W hZ hW]
  unfold interaction integral
  erw [linear_shift Y W (restrict G.odd h t r s φ),smul_smul,sign_product,map_smul]
  rfl

end HTProof.Pairing.Defect.Oriented
end
