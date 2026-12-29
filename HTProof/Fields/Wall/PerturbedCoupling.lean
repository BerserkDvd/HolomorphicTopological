module

public import HTProof.Fields.FiniteCoupling

/-!
# The sum of a coupling on a wall and a small one

Layer F, for statement D13 of `SPEC.md`, section 7. `Wall.perturbed δ n` is the coupling `δ + n` on
a wall, for a coupling `δ` which can have a finite part and a small coupling `n`.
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
