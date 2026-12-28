module

public import HTProof.Fields.Interactions

/-!
# From a local operator to an interaction

Layer F, statement F2. For a family of fields with given parities and scalar
pairings, `G.localClass` takes the class of a density. Only the parities enter
this map. A linear map killing constants and total derivatives kills the
kernel of `G.localClass` by `G.localClass_detect`. Contractions use the pairing
in `OperatorBracket`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

/-- Scalar pairings in a homogeneous basis. -/
structure PairingData (ι : Type) (H T : ℕ) where
  odd : ι → Bool
  pair : ι → ι → ℂ
  parity : ∀ i j, pair i j ≠ 0 →
    (-1 : ℂ) ^ ((odd i).toNat + (odd j).toNat) = (-1 : ℂ) ^ (H+T-1)

namespace PairingData

section
variable {H T : ℕ} {ι : Type} (G : PairingData ι H T)

/-- **The interaction with the density `x`**: the class of the local operator `x` modulo total
derivatives and constants. -/
def localClass : Alg G.odd H →ₗ[ℂ] In G.odd H := (totalsOp G.odd H).mkQ.comp (remove G.odd H)

end

variable {ι : Type} {H T : ℕ} (G : PairingData ι H T)

theorem localClass_scalar (z : ℂ) : G.localClass (algebraMap ℂ _ z) = 0 := by
  change (totalsOp G.odd H).mkQ (remove G.odd H _) = 0
  rw [remove_scalar, map_zero]

theorem localClass_derivative (c : Fin H) (x : Alg G.odd H) :
    G.localClass ((derivatives G.odd H).D c x) = 0 := by
  change (totalsOp G.odd H).mkQ (remove G.odd H _) = 0
  rw [remove_derivative]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.mem_iSup_of_mem c (show _ ∈ LinearMap.range (partialOp G.odd c) from ⟨_, rfl⟩))

/-- A linear map of local operators which vanishes on constants and total derivatives is defined on
interactions. -/
theorem localClass_detect {ι M : Type} {H T : ℕ} [AddCommGroup M] [Module ℂ M]
    (G : PairingData ι H T) (L : Alg G.odd H →ₗ[ℂ] M)
    (hL : ∀ a x, L ((derivatives G.odd H).D a x) = 0) (h1 : L 1 = 0) {x : Alg G.odd H}
    (h : G.localClass x = 0) : L x = 0 := by
  have h2 : totalsOp G.odd H ≤ LinearMap.ker (L.comp (positive G.odd H).subtype) := by
    refine iSup_le fun a => ?_
    rintro _ ⟨y, rfl⟩
    exact hL a y.val
  have h3 : L (x - algebraMap ℂ _ (constant G.odd H x)) = 0 :=
    h2 ((Submodule.Quotient.mk_eq_zero _).mp h)
  rwa [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero, sub_zero] at h3

end PairingData

end HTProof.Pairing.Operator
end
