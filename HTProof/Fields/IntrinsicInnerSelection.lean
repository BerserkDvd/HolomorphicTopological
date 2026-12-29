module

public import HTProof.Fields.IntrinsicEvaluation
public import HTProof.Universal.IntrinsicInteriorSupport

/-!
# The inner graphs which contribute

Layer F, for statement D8 of `SPEC.md`, section 7. Let `C` be a set of vertices of a graph `B` with
defect edges `E`. The set `C` contributes to the anomaly only if the graph `B[C]` satisfies the
condition `Supported`: all edges between vertices on the defect are defect edges, and `τ ≥ 0` for
every set of vertices in `C` which contains an edge.

* `localOperator_zero`: otherwise the weight of `B[C]` is zero.
* `jetMap_inner_zero`: so the contribution of `C` is zero for every polynomial in the derivatives.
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

/-- The weight of the graph on `C` is zero if this graph does not satisfy `Supported`. -/
theorem localOperator_zero (q : Fin k → Fin m × Fin (h+r))
    (hn : ¬ Supported (Graph.Defect.innerMarks D C) (B.induced C)
      (innerSpecies B E C) h t r s) :
    localOperator D C B E q t he hc = 0 := by
  unfold localOperator
  split
  · rename_i hg
    split
    · rename_i hm
      have hz : markedPoly (Graph.Defect.innerMarks D C) (B.induced C) (innerSpecies B E C)
          (B.innerWord C q) t hg hm (inner_allowed D B E C he) hc = 0 := by
        by_contra h
        exact hn (marked_support _ _ _ _ _ _ _ _ h)
      rw [hz,map_zero,smul_zero]
    · rename_i hm
      split
      · rename_i hl
        exfalso
        apply hn
        have hd := Finset.not_nonempty_iff_eq_empty.mp hm
        have hu := no_edges hd (inner_allowed D B E C he)
        rw [hd,hu]
        exact bulk_supported _ hl
      · rfl
  · rfl

/-- **The set `C` contributes only if the graph on `C` satisfies `Supported`.** -/
theorem jetMap_inner_zero (P : EdgeJets m (Fin k) (h+r))
    (hn : ¬ Supported (Graph.Defect.innerMarks D C) (B.induced C)
      (innerSpecies B E C) h t r s) :
    jetMap (R := R) φ D C B E he hc L a w P = 0 := by
  simp only [jetMap,wordMap,localOperator_zero D C B E he hc _ hn,map_zero,zero_smul,
    Finset.sum_const_zero,smul_zero]

end HTProof.Pairing.Defect.Intrinsic
end
