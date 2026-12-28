module

public import HTProof.Fields.ProperInsertion
public import HTProof.Fields.ExteriorEvaluation
public import HTProof.Universal.ProperFaces

/-!
# Evaluating all proper insertions on the test field

Layer F, for D3. The positive-scale integral on each quotient
acts on the result of the first contraction. This is an equality
in the tensor product of test and coupling parameters.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.TestField

open MvPolynomial Graph IntegralSum TensorProduct
open scoped Classical

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} {H T n m k : ℕ} (φ : TestField odd H T σ J) (a : Fin k → ι)
  (ρ : Fin k → Fin (n+1)) (G : Graph (n+1) (m+1)) (r : R) (hk : 0 < k) (hg : G.Connected)
  {L : ℝ} (hd : 0 < H+T) (hL : 0 < L)

include hd hL

theorem edgeWord_proper (q : List (Fin (m+1) × Fin H)) (l : List (Fin k × Fin H)) :
    value (TestIntegral.properFaces L) (φ.edgeWord a ρ r G hg hk q l) =
      (∑ B ∈ G.properLamanSets H T, G.insertionSign B (H+T) •
        φ.evaluateEdges a (collapse B ∘ ρ) (G.contract B) L
          (outerJets G B ρ T (splitJets G B _ _ (edgeSymbol q l)))) ⊗ₜ[ℂ] r := by
  simp only [edgeWord,map_sum,value_single,TestIntegral.properFaces,Finset.sum_smul]
  rw [Finset.sum_comm,TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [evaluateEdges_apply,Finset.smul_sum,TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorProduct.smul_tmul',← TensorProduct.smul_tmul',smul_smul]
  exact congrArg (fun z : ℂ => z • (φ.coefficient a j ⊗ₜ[ℂ] r))
    (insertion_word G B ρ hg hB hd (φ.separated_regular a hk j) hL q l _)

theorem edgePolynomial_proper (U : EdgeJets (m+1) (Fin k) H) :
    value (TestIntegral.properFaces L) (φ.edgePolynomial a ρ G r hk hg U) =
      (∑ B ∈ G.properLamanSets H T, G.insertionSign B (H+T) •
        φ.evaluateEdges a (collapse B ∘ ρ) (G.contract B) L
          (outerJets G B ρ T (splitJets G B _ _ U))) ⊗ₜ[ℂ] r := by
  induction U using MvPolynomial.induction_on' with
  | add P Q hp hq =>
    rw [map_add,map_add,hp,hq]
    simp only [map_add,outerJets_add,smul_add,Finset.sum_add_distrib,add_tmul]
  | monomial p c =>
    have he : edgeSymbol (shiftWord p) (freeWord p) = monomial p (1 : ℂ) := by
      rw [← differences_withEdges,← edgeLift_monomial,differences_lift]
    rw [edgePolynomial_monomial,map_smul,φ.edgeWord_proper a ρ G r hk hg hd hL,he,
      show monomial p c = c • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      TensorProduct.smul_tmul',Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [map_smul,outerJets_smul,map_smul,smul_comm]

omit hd hL in
def afterCollision {m : ℕ} (F : Graph (n+1) m) (B : Finset (Fin (n+1)))
    (L : ℝ) (P : Jets (Letter m (Fin k)) H) : Grassmann σ := by
  cases m with
  | zero => exact 0
  | succ m =>
    exact φ.evaluateEdges a (collapse B ∘ ρ) (F.contract B) L
      (outerJets F B ρ T (rename (stageEquiv F B _ _) P))

theorem proper_evaluation (P : Jets (Letter (m+1) (Fin k)) H) :
    value (TestIntegral.properFaces L)
      (φ.edgePolynomial a ρ G r hk hg (differences _ _ _ P)) =
      (∑ B ∈ G.properLamanSets H T, G.insertionSign B (H+T) •
        φ.afterCollision a ρ G B L P) ⊗ₜ[ℂ] r := by
  rw [φ.edgePolynomial_proper a ρ G r hk hg hd hL]
  congr 1
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← outerJets_stage]
  rfl

end HTProof.Pairing.TestField
end
