module

public import HTProof.Fields.IntrinsicEdgeValue
public import HTProof.Fields.IntrinsicColourTransport
public import HTProof.Fields.IntrinsicEvaluation

/-!
# The contribution of a set of vertices on derivatives of the edges

Layer F, for statement D8 of `SPEC.md`, section 7. A set `B` of vertices of a graph `G` contributes
to the anomaly by the map `wordMap`: the weight of the graph on `B`, inserted into the integral of
the contracted graph. This file writes it in terms of the contraction `exterior` of
`IntrinsicJetInsert.lean`.

* `local_symbol`: the operator `localOperator` is the weight `symbol` of the graph on the set, with
  the momenta replaced by derivatives on the contracted graph.
* `evaluateEdges` is the integral of a graph for a test field and given letters, as a linear map on
  the polynomials in the derivatives of the edges and of the letters. `exteriorValue` is the same
  map on the polynomials in the derivatives of all letters, where the letters of the pairs are
  included.
* `cut_word`: `wordMap` is `evaluateEdges` for the contracted graph, applied to the contraction
  `exterior` of the edges in `B`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open MvPolynomial Graph Graph.Defect TensorProduct Marked
open scoped Classical
variable {n m k h t r s : ℕ}

open Graph.Defect.Intrinsic (innerSpecies outerSpecies inner_allowed)

/-- The operator of the set `C` is the weight of the graph on `C`, with the momenta of its vertices
replaced by derivatives at these vertices and in the shifts of the other edges. -/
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

/-- **The integral of the graph `A` at the scale `L` for the test field `φ`**, as a linear map on
the polynomials in the derivatives of the edges and of the `k` letters. The letter `i` has the label
`a i` and is at the vertex `ρ i`. `D` is the set of the vertices on the defect and `E` the set of
the defect edges. -/
def evaluateEdges : EdgeJets m (Fin k) (h+r) →ₗ[ℂ] Grassmann σ :=
  ∑ j : Fin k → J, (edgeValue D A E ρ (φ.separated a j) L).smulRight (φ.coefficient a j)

/-- The integral as a sum over the components of the test field. -/
theorem evaluateEdges_apply (U : EdgeJets m (Fin k) (h+r)) :
    evaluateEdges φ a ρ D A E L U =
      ∑ j : Fin k → J, edgeValue D A E ρ (φ.separated a j) L U • φ.coefficient a j := by
  simp [evaluateEdges,LinearMap.sum_apply]

/-- The same integral for a polynomial in the derivatives of the two letters of each pair and of the
remaining letters. The derivatives of the two letters of a pair become derivatives of the edge with
opposite signs. -/
def exteriorValue : Jets (Letter m (Fin k)) (h+r) →ₗ[ℂ] Grassmann σ :=
  (evaluateEdges φ a ρ D A E L).comp (differences m (Fin k) (h+r)).toLinearMap

variable (b : R) (hk : 0 < k) (hd : D.Nonempty)
  (G : Graph (n+1) (m+1)) (F : Finset (Fin (m+1))) (he : F ⊆ G.edgeSet D)
  (B : Finset (Fin (n+1))) (hG : G.Connected) (hn : B.Nonempty) (hp : B ≠ Finset.univ)
  (hdim : 0 < h+t) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)

include hk hd hG hn hp hdim hL

/-- **The contribution of the set `B` of vertices**, for the derivatives `q` of the edges and `l` of
the letters, is the integral of the contracted graph after the contraction of the edges in `B`. -/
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
