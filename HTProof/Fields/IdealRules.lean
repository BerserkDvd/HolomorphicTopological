module

public import HTProof.Fields.QuantumFlow

/-!
# The ideal of the parameters

Layer F. The ideal of an algebra of parameters is two-sided. The shift of a coupling in the direction
zero is the inclusion of the parameters.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Operator.PairingData TensorProduct Koszul Graph OddExtension
open Quantum (Change transport inclusion)
open scoped Classical

section Quotient

open Ideal.Quotient (mkₐ mk_surjective mkₐ_surjective eq_zero_iff_mem)

variable {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (J : Ideal R)

/-- A left ideal which is stable under the parity is two-sided. -/
theorem Parameters.twoSided (hs : ∀ x ∈ J, P.parity x ∈ J) : J.IsTwoSided :=
  ⟨fun b ha => right_mem P.parity J P.invol P.graded hs _ b ha⟩

/-- The ideal of the parameters is two-sided. -/
instance Parameters.idealTwoSided : P.ideal.IsTwoSided := P.twoSided P.ideal P.stable

end Quotient

namespace WaveSum

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

section Extension

variable {H T : ℕ}

theorem shiftCoupling_zero {ν : Type} (F : PairingData ν H T) (f : F.SpaceAt P (H+T)) :
    F.shiftCoupling P f 0 = transport F (inclusion P) f :=
  Subtype.ext (add_eq_left.mpr (map_zero _))

end Extension

end WaveSum

end HTProof.Pairing

end
