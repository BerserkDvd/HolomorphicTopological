module

public import HTProof.Fields.IntrinsicOuterSelection
public import HTProof.Universal.IntrinsicInteriorSupport

/-!
# Selection at the first matching

Section 7, F1 and D3. Failure of the inside support test kills
all words of the substituted graph and therefore every response
to the second matching.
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

theorem jetMap_inner_zero (P : EdgeJets m (Fin k) (h+r))
    (hn : ¬ Supported (Graph.Defect.innerMarks D C) (B.induced C)
      (innerSpecies B E C) h t r s) :
    jetMap (R := R) φ D C B E he hc L a w P = 0 := by
  simp only [jetMap,wordMap,localOperator_zero D C B E he hc _ hn,map_zero,zero_smul,
    Finset.sum_const_zero,smul_zero]

end HTProof.Pairing.Defect.Intrinsic
end
