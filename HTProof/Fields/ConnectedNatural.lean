module

public import HTProof.Fields.ShiftedExpansion

/-!
# Connected terms and changes of the parameters

Layer D, for statement D8 of `SPEC.md`, section 7. The contribution of a matching with a connected
graph to the effective action commutes with homomorphisms of the algebras of parameters
(`PairingData.connectedTerm_natural`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord Koszul IntegralSum OddExtension TensorProduct
open scoped Classical

set_option maxHeartbeats 700000

variable {ι J σ R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S] [LinearOrder σ]
  [Fintype σ] [Fintype J] {H T n : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J)
  (f : TestIntegral H T → ℂ) (u : R →ₐ[ℂ] S)

/-- A homomorphism `u` of the algebras of parameters maps the contribution of a matching to the one
with the image of the loop parameter and of the coefficients. -/
theorem connectedTerm_natural (h : R) (x : Fin (n+1) → JetWord ι H)
    (v : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (p : Matching (JetWord.owner x)) :
    u.toLinearMap.lTensor _ (value f (G.connectedTerm φ h x v c p)) =
    value f (G.connectedTerm φ (u h) x v (u ∘ c) p) := by
  unfold connectedTerm
  split
  · simp only [map_smul,TestField.edgePolynomial_map,matchWeight,AlgHom.toLinearMap_apply,
      map_mul,map_pow,collect_map]
  · simp

end HTProof.Pairing.Operator.PairingData

end
