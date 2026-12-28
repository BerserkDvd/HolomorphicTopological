module

public import HTProof.Fields.IntrinsicPlaneSymbol

/-!
# Tangent jets at a pure defect collision and the ordinary Wick jet
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 170000
open MvPolynomial Graph Graph.Defect TensorProduct Marked Operator JetWord Koszul
open Graph.Defect.Intrinsic (extendIndex planePoly purePoly)
variable {n m k l h t r s : ℕ} {ι κ : Type}

variable (F : Graph (n+1) m) (ρ : Fin k → Fin (n+1)) (hc : 0 < r+s)
  (P : Jets (Letter m (Fin k)) h)

theorem plane_insert (hg : F.Connected) (hl : F.Laman h t) (hm : 0 < m) :
    insert Finset.univ F Finset.univ (Function.Embedding.refl _) ρ t hc
      (rename (extendDir r) P) =
    Pairing.diagonal (h+t) (n+1) • rename (extendDir r) (linearI F t ρ P) := by
  cases m with
  | zero => omega
  | succ m =>
    have he : linearI F t ρ (edgeLift _ _ _ (differences _ _ _ P)) =
        linearI F t ρ P := applyI_lift F hg hl ρ P
    rw [← he,insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply,differences_extend]
    generalize differences _ _ _ P = Q
    induction Q using MvPolynomial.induction_on' with
    | add Q U hQ hU => rw [map_add,map_add,map_add,map_add,map_add,hQ,hU,smul_add]
    | monomial d c =>
      rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
        map_smul,map_smul,map_smul,map_smul,map_smul,smul_comm _ c]
      congr 1
      rw [edgeLift_monomial]
      have hq : monomial d (1 : ℂ) = wordJet (shiftWord d).get (variablesOf (freeWord d)) := by
        rw [← Pairing.edgeSymbol_eq,← differences_withEdges,← edgeLift_monomial,differences_lift]
      rw [hq,rename_word,reduce_word,plane_symbol F hc hg,bulkPoly,ite_eq_left hl,
        map_smul,mul_smul_comm]
      congr 1
      change _ * substitute ρ (h+r) _ = _
      rw [substitute_extend,← map_mul]
      apply congrArg
      rw [substitute,map_substituteI F (shiftWord d) X _ (aeval _) (fun i => aeval_X _ i) t]
      exact (applyI_withEdges F hg hl ρ _ _).symm

theorem plane_insert_zero (hg : F.Connected) (hl : ¬ F.Laman h t) :
    insert Finset.univ F Finset.univ (Function.Embedding.refl _) ρ t hc
      (rename (extendDir r) P) = 0 := by
  rw [insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply,differences_extend]
  generalize differences _ _ _ P = Q
  induction Q using MvPolynomial.induction_on' with
  | add Q U hQ hU => rw [map_add,map_add,hQ,hU,add_zero]
  | monomial d c =>
    have hq : monomial d (1 : ℂ) = wordJet (shiftWord d).get (variablesOf (freeWord d)) := by
      rw [← Pairing.edgeSymbol_eq,← differences_withEdges,← edgeLift_monomial,differences_lift]
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,hq,rename_word,reduce_word,plane_symbol F hc hg,bulkPoly,ite_eq_right hl,
      map_zero,smul_zero,map_zero,mul_zero,smul_zero]

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
