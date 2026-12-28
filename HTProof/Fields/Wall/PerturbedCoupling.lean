module

public import HTProof.Fields.FiniteCoupling

/-!
# A coupling on a wall and a small perturbation

Layer F, section 7 of `SPEC.md`. The sum of a coupling on a wall and of a small one.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul Operator.PairingData JetWord
open scoped Classical

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t : ℕ} {P : Parameters R}
  {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

/-- **The coupling `δ + n`** of a wall for a small coupling `n`. -/
def perturbed (δ : FiniteCoupling G A P) (n : (theory G.odd A 0).SpaceAt P (h+t)) :
    FiniteCoupling G A P := δ.add (.ofSmall n)

end HTProof.Pairing.Defect.Intrinsic.Wall

end
