module

public import HTProof.Fields.DefectCollisions
public import HTProof.Fields.DefectReduce

/-!
# The contraction of all edges of a graph and the terms of the vector field

Layer F, for the statements F1 and D3 of `SPEC.md` with a defect (section 7). The contraction
`insert` of the edges of a graph gives a polynomial in the derivatives of the free letters. Here all
vertices of the graph are contracted.

* If a vertex is on the defect, the result is the polynomial `Pairing.Defect.outputSymbol` with
  which the component of the vector field on the defect is defined, up to the normalization of the
  volume (`insert_mixed`).
* If all vertices are in the bulk, it is the polynomial `linearI` with which the brackets of the
  bulk theory are defined, up to the sign `Pairing.diagonal` (`insert_bulk`). It is zero unless the
  graph is Laman (`insert_bulk_zero`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {n m k h t r s : ℕ}

variable (A : Graph (n+1) m) (ρ : Fin k → Fin (n+1)) (hc : 0 < r+s)
  (P : Jets (Letter m (Fin k)) (h+r)) (D : Finset (Fin (n+1)))

/-- **The contraction of a graph with a vertex on the defect** is the polynomial `outputSymbol`, up
to the normalization of the volume of the defect. -/
theorem insert_mixed (hg : A.Connected) (hd : D.Nonempty) :
    insert D A (Function.Embedding.refl _) ρ t hc P =
      (vertexFactor h)⁻¹ • Pairing.Defect.outputSymbol D hd ρ A hg hc t
        (differences _ _ _ P) := by
  rw [insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  generalize differences _ _ _ P = Q
  conv_lhs => rw [Q.as_sum,map_sum]
  rw [Pairing.Defect.outputSymbol,Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have he : monomial d (1 : ℂ) = wordJet (shiftWord d).get (variablesOf (freeWord d)) := by
    rw [← edgeSymbol_eq,← differences_withEdges,← edgeLift_monomial,differences_lift]
  rw [show monomial d (Q.coeff d) = Q.coeff d • monomial d (1 : ℂ) by
    rw [← map_smul,smul_eq_mul,mul_one],he,map_smul,reduce_word,symbol,dite_eq_left hg,
    dite_eq_left hd,map_smul,mul_smul_comm,smul_comm]
  rfl

/-- **The contraction of a Laman graph in the bulk** is the polynomial which defines the brackets,
up to the sign `Pairing.diagonal`. -/
theorem insert_bulk (hg : A.Connected) (hl : A.Laman (h+r) (t+s)) (hm : 0 < m) :
    insert ∅ A (Function.Embedding.refl _) ρ t hc P =
      Pairing.diagonal (h+r+(t+s)) (n+1) • linearI A (t+s) ρ P := by
  cases m with
  | zero => omega
  | succ m =>
    have he : linearI A (t+s) ρ (edgeLift _ _ _ (differences _ _ _ P)) =
        linearI A (t+s) ρ P := applyI_lift A hg hl ρ P
    rw [← he,insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
    generalize differences _ _ _ P = Q
    induction Q using MvPolynomial.induction_on' with
    | add Q U hQ hU => rw [map_add,map_add,map_add,hQ,hU,smul_add]
    | monomial d c =>
      rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
        map_smul,map_smul,map_smul,smul_comm _ c]
      congr 1
      rw [edgeLift_monomial]
      have hq : monomial d (1 : ℂ) = wordJet (shiftWord d).get (variablesOf (freeWord d)) := by
        rw [← edgeSymbol_eq,← differences_withEdges,← edgeLift_monomial,differences_lift]
      rw [hq,reduce_word,symbol,dite_eq_left hg,dite_eq_right (by simp),ite_eq_left hl,
        map_smul,mul_smul_comm,Pairing.diagonal,← mul_assoc,square_sign]
      let v := fun i : Fin (n+1) × Fin (h+r) => jetAt ρ i.1 i.2
      congr 1
      change _ * aeval v (A.substituteI (t+s) (shiftWord d) X) = _
      rw [map_substituteI A (shiftWord d) X v (aeval v) (fun i => aeval_X v i) (t+s)]
      exact (applyI_withEdges A hg hl ρ _ _).symm

/-- The contraction of a graph in the bulk which is not Laman is zero. -/
theorem insert_bulk_zero (hl : ¬ A.Laman (h+r) (t+s)) :
    insert ∅ A (Function.Embedding.refl _) ρ t hc P = 0 := by
  rw [insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  generalize differences _ _ _ P = Q
  induction Q using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,hP,hQ,add_zero]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,← variablesOf_list,reduce_list]
    simp [symbol,hl]

end HTProof.Pairing.Marked
end
