module

public import HTProof.Fields.IntrinsicExteriorValue

/-!
# The contribution of a set of vertices as two successive contractions

Layer F, for statement D8 of `SPEC.md`, section 7. Let `B` be a set of vertices of a graph `G`.

* `cut_polynomial` extends the formula `cut_word` of `IntrinsicExteriorValue.lean` to all
  polynomials in the derivatives of the edges and of the letters.
* `cut_evaluation`: for a polynomial in the derivatives of all letters, the contribution `jetMap` of
  `B` is computed in two steps. First the pairs with both letters at vertices in `B` are contracted
  (`insert`), and then the contracted graph is integrated (`exteriorValue`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open MvPolynomial Graph Graph.Defect TensorProduct Marked
open scoped Classical
variable {n m k h t r s : ℕ}

open Graph.Defect.Intrinsic (innerSpecies outerSpecies inner_allowed)

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι)
  (ρ : Fin k → Fin (n+1)) (D : Finset (Fin (n+1))) (A : Graph (n+1) m) (E : Finset (Fin m)) (L : ℝ)

variable (b : R) (hk : 0 < k) (hd : D.Nonempty)
  (G : Graph (n+1) (m+1)) (F : Finset (Fin (m+1))) (he : F ⊆ G.edgeSet D)
  (B : Finset (Fin (n+1))) (hG : G.Connected) (hn : B.Nonempty) (hp : B ≠ Finset.univ)
  (hdim : 0 < h+t) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)

include hk hd hG hn hp hdim hL

/-- The contribution of the set `B` for a polynomial `U` in the derivatives of the edges and of the
letters. -/
theorem cut_polynomial (U : EdgeJets (m+1) (Fin k) (h+r)) :
    jetMap φ D B G F he hc L a ρ U b =
      evaluateEdges φ a (Graph.collapse B ∘ ρ) (outerMarks D B) (G.contract B) (outerSpecies G F B) L
        (exterior G B D F ρ t hc (splitJets G B _ _ U)) ⊗ₜ[ℂ] b := by
  conv_rhs => rw [U.as_sum,map_sum,map_sum,map_sum,TensorProduct.sum_tmul]
  rw [jetMap,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hz : Pairing.edgeSymbol (shiftWord p) (freeWord p) = monomial p (1 : ℂ) := by
    rw [← differences_withEdges,← edgeLift_monomial,differences_lift]
  rw [LinearMap.smul_apply,cut_word φ a ρ D b hk hd G F he B hG hn hp hdim hc hL,hz,
    show monomial p (U.coeff p) = U.coeff p • monomial p (1 : ℂ) by
      rw [← map_smul,smul_eq_mul,mul_one],map_smul,map_smul,map_smul,
    ← TensorProduct.smul_tmul']

/-- **The contribution of the set `B`** is the integral of the contracted graph after the
contraction of the pairs with both letters at vertices in `B`. -/
theorem cut_evaluation (P : Jets (Letter (m+1) (Fin k)) (h+r)) :
    jetMap φ D B G F he hc L a ρ (differences _ _ _ P) b =
      exteriorValue φ a (Graph.collapse B ∘ ρ) (outerMarks D B) (G.contract B) (outerSpecies G F B) L
        (insert (innerMarks D B) (G.induced B) (innerSpecies G F B) (B.orderEmbOfFin rfl).toEmbedding
          (remainingOwner ρ G B) t hc (rename (stageEquiv G B _ _) P)) ⊗ₜ[ℂ] b := by
  rw [cut_polynomial φ a ρ D b hk hd G F he B hG hn hp hdim hc hL,← exterior_stage]
  rfl

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
