module

public import HTProof.Fields.IntrinsicExterior
public import HTProof.Universal.IntrinsicPlaneValue

/-!
# Support and autonomous evaluation of the exterior map

Section 7, F1 and D3. Test the species after contraction. A bulk
edge whose endpoints become confined kills the whole jet map. On
a wholly confined quotient evaluate on the intrinsic test form.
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

theorem wordMap_plane (hk : 0 < k) (hm : Graph.Defect.outerMarks D C = Finset.univ) :
    wordMap φ D C B E he hc L a w q l =
      ∑ j : Fin k → J,
        planeFunctional B E C q.get (φ.remainderForm a j w l) L (φ.remainder_test a j hk w l)
          (localOperator D C B E q.get t he hc) • TensorProduct.mk ℂ _ R (φ.coefficient a j) := by
  unfold wordMap
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [contracted_plane D B E C q.get _ L (φ.remainder_test a j hk w l) hm he hc]

theorem wordMap_zero (hn : ¬ Supported (Graph.Defect.outerMarks D C)
    (B.contract C) (outerSpecies B E C) h t r s) :
    wordMap (R := R) φ D C B E he hc L a w q l = 0 := by
  unfold wordMap
  refine Finset.sum_eq_zero fun j _ => ?_
  have hz : contracted D B E C q.get (φ.remainderForm a j w l) L = 0 := by
    by_contra h
    exact hn (contracted_support _ _ _ _ q.get _ _ he hc h)
  rw [hz,LinearMap.zero_apply,zero_smul]

theorem jetMap_zero (P : EdgeJets m (Fin k) (h+r))
    (hn : ¬ Supported (Graph.Defect.outerMarks D C) (B.contract C) (outerSpecies B E C) h t r s) :
    jetMap (R := R) φ D C B E he hc L a w P = 0 := by
  unfold jetMap
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [wordMap_zero _ _ _ _ _ _ _ _ _ _ _ _ hn,smul_zero]

end HTProof.Pairing.Defect.Intrinsic
end
