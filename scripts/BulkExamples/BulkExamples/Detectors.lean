module

public import HTProof.Fields.VariationalDerivative

/-!
# Detecting nonzero interactions

Euler differentiation kills constants and total derivatives. Two ordinary
jet derivatives then isolate a cubic coefficient in the resulting operator.
-/

@[expose] public section
noncomputable section
namespace BulkExamples
open HTProof.Pairing Operator
open scoped Classical

variable {ι : Type} {H T : ℕ} (G : PairingData ι H T)

theorem detect (a b c : ι) {F : Alg G.odd H}
    (h : constant G.odd H (partialJet G.odd c 0
      (partialJet G.odd b 0 (euler G.odd a F))) ≠ 0) :
    G.localClass F ≠ 0 := by
  intro hz
  apply h
  rw [G.euler_class a hz, map_zero, map_zero, map_zero]

theorem cubic_ne (a b c : ι) (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) :
    G.localClass (jet G.odd a 0 * jet G.odd b 0 * jet G.odd c 0) ≠ 0 := by
  apply detect G a b c
  rw [euler_partial _ _ _ (by
    intro p hp
    simp [partialJet_mul, partialJet_jet, Ne.symm hp])]
  simp [partialJet_mul, partialJet_jet, hba, hca, hcb]

end BulkExamples
