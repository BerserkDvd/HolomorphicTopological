module

public import HTProof.Fields.ShiftedExpansion

/-!
# Connected terms and changes of the parameters

Layer F. The contribution of a connected graph to the effective action commutes with morphisms of the
algebra of parameters.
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
