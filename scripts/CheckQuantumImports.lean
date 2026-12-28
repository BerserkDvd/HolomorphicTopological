module

import HTProof.Fields.QuantumFamilies

/-!
# Natural functions detect solutions

This client uses only scalar functions of couplings.
-/

open HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Quantum

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}
  {G : PairingData ι H T} (hd : 0 < H+T) (hG : G.fields.Compatible)
  {P : Parameters R} (g : G.SpaceAt P (H+T))

-- Fixed points are detected by the differential on just the linear coordinates.
example : flow P G hd hG g = transport G (inclusion P) g ↔
    ∀ p, atPoint P g (differential G hd hG (linearFamily G p)) = 0 :=
  (flow_eq_iff P G hd hG g).trans (linear_mc_iff hd hG g).symm

-- At such a point changing a representative by a boundary has no effect.
example (h : flow P G hd hG g = transport G (inclusion P) g)
    (F K : Quantum.Family G) :
    atPoint P g (F + differential G hd hG K) = atPoint P g F := by
  have hK := (differential_mc_iff hd hG g).mpr ((flow_eq_iff P G hd hG g).mp h) K
  rw [map_add, hK, add_zero]
