module

public import HTProof.Fields.IntrinsicEdgeValue
public import HTProof.Fields.IntrinsicColourTransport
public import HTProof.Fields.IntrinsicEvaluation

/-!
# Resolving exterior derivatives on individual surviving letters

Section 7, D3. Evaluate the polynomial against the quotient amplitude.
The inner operator receives both the jets of the residual test fields
and the appropriate signed shifts of the exterior edges.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open MvPolynomial Graph Graph.Defect TensorProduct Marked
open scoped Classical
variable {n m k h t r s : ℕ}

open Graph.Defect.Intrinsic (innerSpecies outerSpecies inner_allowed)

theorem local_symbol (D C : Finset (Fin (n+1))) (G : Graph (n+1) m) (E : Finset (Fin m))
    (u : Fin k → Fin m × Fin (h+r)) (he : E ⊆ G.edgeSet D) (hc : 0 < r+s) :
    localOperator D C G E u t he hc =
      aeval (G.momentumOperator C)
        (symbol (innerMarks D C) (G.induced C) (innerSpecies G E C) t hc (G.innerWord C u)) := by
  rw [localOperator,symbol]
  split
  · split
    · rw [dite_eq_left (inner_allowed D G E C he),map_smul]
    · split
      · rw [map_smul,insertionPoly,
          map_substituteI _ _ _ (G.momentumOperator C) _ (fun _ => aeval_X _ _) (t+s)]
      · rw [map_zero]
  · rw [map_zero]

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι)
  (ρ : Fin k → Fin (n+1)) (D : Finset (Fin (n+1))) (A : Graph (n+1) m) (E : Finset (Fin m)) (L : ℝ)

def evaluateEdges : EdgeJets m (Fin k) (h+r) →ₗ[ℂ] Grassmann σ :=
  ∑ j : Fin k → J, (edgeValue D A E ρ (φ.separated a j) L).smulRight (φ.coefficient a j)

theorem evaluateEdges_apply (U : EdgeJets m (Fin k) (h+r)) :
    evaluateEdges φ a ρ D A E L U =
      ∑ j : Fin k → J, edgeValue D A E ρ (φ.separated a j) L U • φ.coefficient a j := by
  simp [evaluateEdges,LinearMap.sum_apply]

def exteriorValue : Jets (Letter m (Fin k)) (h+r) →ₗ[ℂ] Grassmann σ :=
  (evaluateEdges φ a ρ D A E L).comp (differences m (Fin k) (h+r)).toLinearMap

variable (b : R) (hk : 0 < k) (hd : D.Nonempty)
  (G : Graph (n+1) (m+1)) (F : Finset (Fin (m+1))) (he : F ⊆ G.edgeSet D)
  (B : Finset (Fin (n+1))) (hG : G.Connected) (hn : B.Nonempty) (hp : B ≠ Finset.univ)
  (hdim : 0 < h+t) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)

include hk hd hG hn hp hdim hL

theorem cut_word (q : List (Fin (m+1) × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    wordMap φ D B G F he hc L a ρ q l b =
      evaluateEdges φ a (Graph.collapse B ∘ ρ) (outerMarks D B) (G.contract B) (outerSpecies G F B) L
        (exterior G B D F ρ t hc (splitJets G B _ _ (Pairing.edgeSymbol q l))) ⊗ₜ[ℂ] b := by
  rw [wordMap,LinearMap.sum_apply,evaluateEdges_apply,TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply,TensorProduct.mk_apply,← TensorProduct.smul_tmul',
    local_symbol,exterior_word]
  exact congrArg (fun z : ℂ => z • (φ.coefficient a j ⊗ₜ[ℂ] b))
    (contracted_resolve D G F ρ B hG hd he hdim hc hn hp (φ.separated_regular a hk j) hL q l _)

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
