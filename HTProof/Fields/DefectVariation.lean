module

public import HTProof.Fields.DefectOddSum

/-!
# Coupled effective action and its odd derivative

Section 7, D2 and D3. Define the effective action on coupling
classes and compute the right coefficient of its odd translate
in two arbitrary quadratic directions.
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

def atClass (P : Parameters R) (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd P h t r)
    (compat : G.fields.Compatible) (codim : 0 < r+s) (L : ℝ) : Response σ R :=
  action φ (Classical.choice (presentation_exists G P _ g))
    (Classical.choice (presentation_exists (labels G.odd h t r) P _ δ)) compat codim L

include B Y hL in
theorem atClass_eq : atClass φ P g δ hG hc L = action φ B Y hG hc L :=
  action_congr φ _ _ hG hc hL B Y

def variation (P : Parameters R) (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd P h t r)
    (compat : G.fields.Compatible) (codim : 0 < r+s)
    (z : G.SpaceAt P (h+r+(t+s)+1)) (w : (labels G.odd h t r).SpaceAt P (h+t+1))
    (L : ℝ) : Response σ R :=
  (-1 : ℂ)^(h+r+(t+s)+1) • (coeff P.parity).lTensor _
    (atClass φ P.extend (G.shiftCoupling P g z) ((labels G.odd h t r).shiftCoupling P δ w)
      compat codim L)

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
