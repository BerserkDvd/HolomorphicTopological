module

public import HTProof.Fields.DefectInsert

/-!
# Evaluation of the two successive contractions

Section 7, F1 and D3. Evaluate the ordinary and the inserted
polynomials in the same exterior amplitude. The coefficient ring
and the test field parameters are retained throughout.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι)
  (ρ : Fin k → Fin (n+1)) (D : Finset (Fin (n+1))) (A : Graph (n+1) m) (L : Λ)

def evaluateEdges : EdgeJets m (Fin k) (h+r) →ₗ[ℂ] Grassmann σ :=
  ∑ j : Fin k → J, (edgeValue D A ρ (φ.separated a j) L).smulRight (φ.coefficient a j)

theorem evaluateEdges_apply (U : EdgeJets m (Fin k) (h+r)) :
    evaluateEdges φ a ρ D A L U =
      ∑ j : Fin k → J, edgeValue D A ρ (φ.separated a j) L U • φ.coefficient a j := by
  simp [evaluateEdges,LinearMap.sum_apply]

def exteriorValue : Jets (Letter m (Fin k)) (h+r) →ₗ[ℂ] Grassmann σ :=
  (evaluateEdges φ a ρ D A L).comp (differences m (Fin k) (h+r)).toLinearMap

def graphSeries (L : Λ) {M : Type} [AddCommGroup M] [Module ℂ M] :
    Series h t r s M →ₗ[ℂ] M :=
  Series.eval fun d => graphIntegral d.D d.G d.q d.a L

variable (b : R) (hk : 0 < k) (hd : D.Nonempty) (hg : A.Connected)

theorem integral_polynomial (hm : 0 < m) (U : EdgeJets m (Fin k) (h+r)) :
    graphSeries L (Pairing.Defect.polynomial φ D hd a ρ b A hg hk U) =
      evaluateEdges φ a ρ D A L U ⊗ₜ[ℂ] b := by
  cases m with
  | zero => omega
  | succ m =>
    conv_rhs => rw [U.as_sum,map_sum,TensorProduct.sum_tmul]
    simp only [Pairing.Defect.polynomial,graphSeries,map_sum,map_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show monomial p (U.coeff p) = U.coeff p • monomial p (1 : ℂ) by
      rw [← map_smul,smul_eq_mul,mul_one],map_smul,← TensorProduct.smul_tmul',
      evaluateEdges_apply,TensorProduct.sum_tmul]
    simp only [Pairing.Defect.edgeWord,map_sum,Series.eval,Finsupp.lsum_single,
      LinearMap.smul_apply,LinearMap.id_apply,edgeValue_monomial,← TensorProduct.smul_tmul']
    rfl

theorem effective_polynomial (L : ℝ) (b : R) (hk : 0 < k) (hd : D.Nonempty)
    (hg : A.Connected) (hm : 0 < m) (U : EdgeJets m (Fin k) (h+r)) :
    (Pairing.Defect.polynomial φ D hd a ρ b A hg hk U).effective L =
      evaluateEdges φ a ρ D A L U ⊗ₜ[ℂ] b :=
  integral_polynomial φ a ρ D A L b hk hd hg hm U

variable (G : Graph (n+1) (m+1)) (B : Finset (Fin (n+1))) (hG : G.Connected)
  (hn : B.Nonempty) (hi : (G.induced B).Connected) (hp : B ≠ Finset.univ)
  (hc : 0 < r+s) {L : Λ} (hL : 0 < L)

include hn hi hp hL

theorem cut_word (q : List (Fin (m+1) × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    Series.eval (Pairing.Defect.Oriented.atCut B hc L)
        (Pairing.Defect.edgeWord φ D hd a ρ b G hG hk q l) =
      insertionOrientation D G B h t r s •
        (evaluateEdges φ a (collapse B ∘ ρ) (outerMarks D B) (G.contract B) L
          (exterior G B D ρ t hc (splitJets G B _ _ (edgeSymbol q l))) ⊗ₜ[ℂ] b) := by
  rw [evaluateEdges_apply,TensorProduct.sum_tmul,Finset.smul_sum]
  simp only [Pairing.Defect.edgeWord,map_sum,Series.eval,Finsupp.lsum_single,
    LinearMap.smul_apply,LinearMap.id_apply,← TensorProduct.smul_tmul']
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pairing.Defect.Oriented.atCut,dite_true,eq_self]
  change Pairing.Defect.Oriented.contractAt D G B q.get (partialJet ρ l (φ.separated a j)) L
    (cutOperator D G B q.get t hc) • (φ.coefficient a j ⊗ₜ[ℂ] b) = _
  rw [cut_symbol D G hc B hn hi,map_smul,smul_assoc,exterior_word,
    contracted_resolve D G ρ B hG hd hc hn hp (φ.separated_regular a hk j) hL]
  rfl

theorem cut_polynomial (U : EdgeJets (m+1) (Fin k) (h+r)) :
    Series.eval (Pairing.Defect.Oriented.atCut B hc L)
        (Pairing.Defect.polynomial φ D hd a ρ b G hG hk U) =
      insertionOrientation D G B h t r s •
        (evaluateEdges φ a (collapse B ∘ ρ) (outerMarks D B) (G.contract B) L
          (exterior G B D ρ t hc (splitJets G B _ _ U)) ⊗ₜ[ℂ] b) := by
  conv_rhs => rw [U.as_sum,map_sum,map_sum,map_sum,TensorProduct.sum_tmul,Finset.smul_sum]
  simp only [Pairing.Defect.polynomial,map_sum,map_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have he : edgeSymbol (shiftWord p) (freeWord p) = monomial p (1 : ℂ) := by
    rw [← differences_withEdges,← edgeLift_monomial,differences_lift]
  rw [cut_word φ a ρ D b hk hd G B hG hn hi hp hc hL,he,
    show monomial p (U.coeff p) = U.coeff p • monomial p (1 : ℂ) by
      rw [← map_smul,smul_eq_mul,mul_one],map_smul,map_smul,map_smul,
    ← TensorProduct.smul_tmul',smul_comm]

theorem cut_evaluation (P : Jets (Letter (m+1) (Fin k)) (h+r)) :
    Series.eval (Pairing.Defect.Oriented.atCut B hc L)
        (Pairing.Defect.polynomial φ D hd a ρ b G hG hk (differences _ _ _ P)) =
      insertionOrientation D G B h t r s •
        (exteriorValue φ a (collapse B ∘ ρ) (outerMarks D B) (G.contract B) L
          (insert (innerMarks D B) (G.induced B) (B.orderEmbOfFin rfl).toEmbedding
            (remainingOwner ρ G B) t hc (rename (stageEquiv G B _ _) P)) ⊗ₜ[ℂ] b) := by
  rw [cut_polynomial φ a ρ D b hk hd G B hG hn hi hp hc hL,← exterior_stage]
  rfl

end HTProof.Pairing.Marked
end
