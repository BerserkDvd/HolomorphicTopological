module

public import HTProof.Fields.DefectLambdaPermutation

/-!
# Outputs of mixed brackets at momentum zero

Layer F, for statement D8 of `SPEC.md`, section 7, for a defect without fields of its own. The
output of a mixed bracket has the sum of the momenta of the inputs along the defect. The spaces of
the possible outputs (`Momentum.Target`) are in `DefectLambdaTerms.lean`, and their identifications
(`Momentum.identify`) are in `DefectLambdaPermutation.lean`. If all inputs have momentum zero, a
permutation of the inputs does not change the output (`Momentum.identify_zero`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Momentum

open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical

variable {ι R : Type} {n h t r s : ℕ}

open Oriented

variable [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)}

/-- For inputs without momenta the identification for a permutation of the inputs is the identity.
-/
theorem identify_zero (G : PairingData ι (h+r) (t+s)) (π : Equiv.Perm (Fin (n+1)))
    (x : Target G.odd h r (0 : Fin (n+1) → Lambda.Mom (h+r)) R) :
    identify G π 0 x = x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,ha,hb]
  | tmul a b =>
    rw [identify,LinearMap.rTensor_tmul]
    induction a using Submodule.Quotient.induction_on
    rfl

end HTProof.Pairing.Defect.Momentum

end
