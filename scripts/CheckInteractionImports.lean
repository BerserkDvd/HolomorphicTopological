module

import HTProof.Fields.PairingData

/-!
# F2 from the public interface

Run `lake env lean scripts/CheckInteractionImports.lean` after building
`HTProof.Fields.PairingData`. This client uses the same import for every field
space. The proofs use only the public laws of the map from densities to
interactions.
-/

open HTProof.Pairing.Operator

variable {ι : Type} {H T : ℕ} (G : PairingData ι H T)

-- Adding a constant does not affect integration by parts.
example (a : Fin H) (x y : Alg G.odd H) (z : ℂ) :
    G.localClass (algebraMap ℂ _ z + (derivatives G.odd H).D a x * y) =
      -G.localClass (x * (derivatives G.odd H).D a y) := by
  have h := G.localClass_derivative a (x * y)
  rw [HTProof.Pairing.Derivatives.leibniz, map_add, add_eq_zero_iff_eq_neg] at h
  rw [map_add, G.localClass_scalar, zero_add, h]

-- A linear map that kills constants and derivatives agrees on equivalent densities.
example {M : Type} [AddCommGroup M] [Module ℂ M] (L : Alg G.odd H →ₗ[ℂ] M)
    (hd : ∀ i x, L ((derivatives G.odd H).D i x) = 0) (h1 : L 1 = 0)
    (x y : Alg G.odd H) (h : G.localClass x = G.localClass y) : L x = L y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply G.localClass_detect L hd h1
  rw [map_sub, h, sub_self]
