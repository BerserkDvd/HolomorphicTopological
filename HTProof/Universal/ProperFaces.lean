module

public import HTProof.Universal.IntegralSum

/-!
# Removing the whole collision

Layer U, for D3. After subtracting the diagonal action the
insertion sum runs over proper induced Laman subgraphs.
-/

@[expose] public section
noncomputable section

namespace HTProof

open IntegralSum

variable {H T : ℕ}

def TestIntegral.properFaces (L : ℝ) : TestIntegral H T → ℂ
  | vertex .. => 0
  | edges G _ _ ha q => ∑ C ∈ G.properLamanSets H T,
      (G.contract C).insertionAmplitude (G.insertion C ha q (G.insertionSign C (H+T))) L

theorem IntegralSum.properFaces_eq {M : Type} [AddCommGroup M] [Module ℂ M]
    (s : IntegralSum H T M) (L : ℝ) :
    value (TestIntegral.properFaces L) s =
      value (TestIntegral.insertion L) s - value TestIntegral.diagonal s := by
  rw [value_eq,value_eq,value_eq,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← sub_smul]
  cases d <;> simp [TestIntegral.properFaces,TestIntegral.insertion,TestIntegral.diagonal]

end HTProof
end
