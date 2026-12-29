module

public import HTProof.Fields.IntrinsicExteriorValue
public import HTProof.Fields.IntrinsicTarget

/-!
# The contraction of a mixed graph is its term in the vector field

Layer F, for statement D8 of `SPEC.md`, section 7. Let `A` be a connected graph with vertices in the
bulk and on the defect, and `ρ` the vertices of the remaining letters.

* `insert_mixed`: the contraction `insert` of its pairs of letters is the polynomial `outputSymbol`
  of the vector field, divided by the normalization `vertexFactor h` of the integral over the
  defect.
* `mixed_zero`: this polynomial is zero unless `τ = 0` for the graph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 750000
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {n m k h t r s : ℕ}

variable (A : Graph (n+1) m) (ρ : Fin k → Fin (n+1)) (hc : 0 < r+s)
  (P : Jets (Letter m (Fin k)) (h+r)) (D : Finset (Fin (n+1))) (E : Finset (Fin m))

/-- The contraction of the pairs of a connected graph with vertices in the bulk and on the defect,
in terms of its polynomial in the vector field. -/
theorem insert_mixed (hg : A.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (he : E ⊆ A.edgeSet D) :
    insert D A E (Function.Embedding.refl _) ρ t hc P =
      (vertexFactor h)⁻¹ • Intrinsic.outputSymbol D hd hu ρ A hg E he hc t
        (differences _ _ _ P) := by
  rw [insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  generalize differences _ _ _ P = Q
  conv_lhs => rw [Q.as_sum,map_sum]
  rw [Intrinsic.outputSymbol,Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd₀ : monomial d (1 : ℂ) = wordJet (shiftWord d).get (variablesOf (freeWord d)) := by
    rw [← Pairing.edgeSymbol_eq,← differences_withEdges,← edgeLift_monomial,differences_lift]
  rw [show monomial d (Q.coeff d) = Q.coeff d • monomial d (1 : ℂ) by
    rw [← map_smul,smul_eq_mul,mul_one],hd₀,map_smul,reduce_word,symbol,dite_eq_left hg,
    dite_eq_left hd,dite_eq_left he,Graph.Defect.Intrinsic.markedPoly,
    dite_eq_left hu,map_smul,mul_smul_comm,smul_comm]
  rfl


/-- The polynomial of a graph in the vector field is zero unless `τ = 0`. -/
theorem mixed_zero (hg : A.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (he : E ⊆ A.edgeSet D) (hn : Graph.Defect.Intrinsic.tau D A E Finset.univ h t r s ≠ 0)
    (Q : EdgeJets m (Fin k) (h+r)) :
    Intrinsic.outputSymbol D hd hu ρ A hg E he hc t Q = 0 :=
  outputSymbol_zero hc D hd hu ρ A hg E he Q fun hl => hn hl.1

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
