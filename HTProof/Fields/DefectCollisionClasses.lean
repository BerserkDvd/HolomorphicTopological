module

public import HTProof.Fields.DefectCollisionDescent

/-!
# The vector field on the interactions of a defect without own fields

Layer F, section 7 of `SPEC.md`. The vector field depends only on the interactions, not on the words
which present them.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Oriented

open Operator Filter Topology Graph TensorProduct
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ} {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)} {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s)

def defectMC (P : Parameters R) (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd P h t r)
    (codim : 0 < r+s) : (labels G.odd h t r).SpaceAt P (h+t+1) :=
  let X := Classical.choice (presentation_exists G P _ g)
  let Z := Classical.choice (presentation_exists (labels G.odd h t r) P _ δ)
  ⟨eta X Z codim,couplings_mono _ _ _ _ (Ideal.pow_le_self (by decide : 2 ≠ 0))
    (eta_quadratic X Z codim)⟩

include hG in
theorem defectMC_eq : (defectMC P g δ hc).val = eta B Y hc :=
  eta_congr _ _ hG hc B Y

end HTProof.Pairing.Defect.Oriented

end
