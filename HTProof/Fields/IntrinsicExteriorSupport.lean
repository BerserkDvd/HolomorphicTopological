module

public import HTProof.Fields.IntrinsicEvaluation
public import HTProof.Universal.IntrinsicPlaneValue

/-!
# The contracted graphs which contribute

Layer F, for statement D8 of `SPEC.md`, section 7. Let `C` be a set of vertices of a graph `B`, with
the set `D` of vertices on the defect and the set `E` of defect edges.
`jetMap φ D C B E he hc L a w P` is the contribution of `C` as a linear map of the coefficient
(`IntrinsicEvaluation.lean`).

* `wordMap_zero`, `jetMap_zero`: it is zero unless the contracted graph satisfies the condition
  `Graph.Defect.Intrinsic.Supported`: all edges between vertices on the defect are defect edges, and
  `τ ≥ 0` for every set of vertices which contains an edge. For example it is zero if a bulk edge
  joins two vertices which are on the defect after the contraction.
* `wordMap_plane`: if all vertices of the contracted graph are on the defect, the contribution is an
  integral over the defect with the propagators of the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Graph.Defect.Intrinsic Operator TensorProduct Koszul
open scoped Classical
variable {n m h t r s k : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J] {odd : ι → Bool}
  (φ : TestField odd (h+r) (t+s) σ J)
  (D C : Finset (Fin (n+1))) (B : Graph (n+1) m) (E : Finset (Fin m))
  (he : E ⊆ B.edgeSet D) (hc : 0 < r+s) (L : ℝ)
  (a : Fin k → ι) (w : Fin k → Fin (n+1))

variable (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r)))

/-- If all vertices of the contracted graph are on the defect, the integral of the contracted graph
is that of the theory on the defect with the restricted test form. It is zero if the contracted
graph has a bulk edge or a normal derivative in the shift of an edge
(`Graph.Defect.Intrinsic.planeFunctional`). -/
theorem wordMap_plane (hk : 0 < k) (hm : Graph.Defect.outerMarks D C = Finset.univ) :
    wordMap φ D C B E he hc L a w q l =
      ∑ j : Fin k → J,
        planeFunctional B E C q.get (φ.remainderForm a j w l) L (φ.remainder_test a j hk w l)
          (localOperator D C B E q.get t he hc) • TensorProduct.mk ℂ _ R (φ.coefficient a j) := by
  unfold wordMap
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [contracted_plane D B E C q.get _ L (φ.remainder_test a j hk w l) hm he hc]

/-- The set `C` contributes only if the contracted graph satisfies `Supported`, for given
derivatives `q` of the edges and `l` of the remaining letters. -/
theorem wordMap_zero (hn : ¬ Supported (Graph.Defect.outerMarks D C)
    (B.contract C) (outerSpecies B E C) h t r s) :
    wordMap (R := R) φ D C B E he hc L a w q l = 0 := by
  unfold wordMap
  refine Finset.sum_eq_zero fun j _ => ?_
  have hz : contracted D B E C q.get (φ.remainderForm a j w l) L = 0 := by
    by_contra h
    exact hn (contracted_support _ _ _ _ q.get _ _ he hc h)
  rw [hz,LinearMap.zero_apply,zero_smul]

/-- **The set `C` contributes only if the contracted graph satisfies `Supported`**, for every
polynomial `P` in the derivatives. -/
theorem jetMap_zero (P : EdgeJets m (Fin k) (h+r))
    (hn : ¬ Supported (Graph.Defect.outerMarks D C) (B.contract C) (outerSpecies B E C) h t r s) :
    jetMap (R := R) φ D C B E he hc L a w P = 0 := by
  unfold jetMap
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [wordMap_zero _ _ _ _ _ _ _ _ _ _ _ _ hn,smul_zero]

end HTProof.Pairing.Defect.Intrinsic
end
