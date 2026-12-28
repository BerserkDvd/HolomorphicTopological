module

import HTProof.Fields.QuantumFirstOrder

/-!
# First jets of natural functions

The product rule is valid at any coupling. At a solution the first jet also
intertwines the two differentials.
-/

open HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Quantum
open TensorProduct

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}
  {G : PairingData ι H T} {P : Parameters R} (g : G.SpaceAt P (H+T))
  (J : Infinitesimals P) (F K : Quantum.Family G) (x : G.Direction J (H+T))

-- The product of two functions vanishing at g has zero first jet there.
example (hf : atPoint P g F = 0) (hk : atPoint P g K = 0) :
    jet G g J (F * K) x = 0 := by
  rw [jet_mul, hf, hk, mul_zero, zero_mul, add_zero]

-- Closed directions annihilate derivatives of natural functions.
example (hd : 0 < H+T) (hG : G.fields.Compatible) (hg : G.eta hd hG P g = 0)
    (hx : G.linearPart hd hG g J x = 0) :
    jet G g J (rightD G hd hG F) x = 0 := by
  rw [jet_right G hd hG g J F hg, hx, map_zero]

-- Inserting an exact interaction into a closed function gives zero.
example (hd : 0 < H+T) (hG : G.fields.Compatible) (hg : G.eta hd hG P g = 0)
    (a : In G.odd H ⊗[ℂ] R) (hf : rightD G hd hG F = 0) :
    insertion G g (G.differential hd hG g a) F = 0 := by
  rw [← insertion_right G hd hG g F a hg, hf, map_zero]
