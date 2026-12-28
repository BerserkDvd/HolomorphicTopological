module

public import HTProof.Fields.IntrinsicCutWeight

/-!
# Contracted amplitudes as maps on the coefficient ring

Section 7, F1 and D3. Remove the scalar orientation from the
position integral. Keep the full exterior graph and all free jets.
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

def evaluate (hc : 0 < r+s) (L : ℝ) : Mixed h t r s σ R →ₗ[ℂ] Response σ R :=
  Series.eval (fun d => allCuts d.D d.G d.E d.allowed h t r s hc d.q d.a L)

def wordMap (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    R →ₗ[ℂ] Response σ R :=
  ∑ j : Fin k → J,
    contracted D B E C q.get (φ.remainderForm a j w l) L (localOperator D C B E q.get t he hc) •
      TensorProduct.mk ℂ _ R (φ.coefficient a j)

def jetMap (P : EdgeJets m (Fin k) (h+r)) : R →ₗ[ℂ] Response σ R :=
  ∑ p ∈ P.support, P.coeff p • wordMap φ D C B E he hc L a w (shiftWord p) (freeWord p)

variable (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hg : B.Connected) (hk : 0 < k) (b : R)

theorem word_contractions (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    evaluate hc L (edgeWord φ D hd hu a w b B hg hk E he q l) =
      ∑ S ∈ Finset.univ.erase Finset.univ,
        if active S B ∧ Graph.Defect.Intrinsic.tau D B E S h t r s = 0 then
          wordMap φ D S B E he hc L a w q l (insertionOrientation D B E S h t r s • b)
        else 0 := by
  cases m with
  | zero =>
    have hn (S : Finset (Fin (n+1))) : ¬ active S B := fun h =>
      let ⟨i,_⟩ := h.2.1
      Fin.elim0 i
    simp [evaluate,edgeWord,hn]
  | succ m =>
    simp only [evaluate,edgeWord,Series.eval,map_sum,Finsupp.lsum_single,
      LinearMap.smul_apply,LinearMap.id_apply]
    simp only [allCuts,Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [split_operator D S B E _ he hc hg]
    split
    · simp only [map_smul,wordMap,LinearMap.sum_apply,LinearMap.smul_apply,
        TensorProduct.mk_apply,Finset.smul_sum,smul_smul,smul_eq_mul]
    · simp

theorem jet_contractions (P : EdgeJets m (Fin k) (h+r)) :
    evaluate hc L (polynomial φ D hd hu a w b B hg hk E he P) =
      ∑ S ∈ Finset.univ.erase Finset.univ,
        if active S B ∧ Graph.Defect.Intrinsic.tau D B E S h t r s = 0 then
          jetMap φ D S B E he hc L a w P (insertionOrientation D B E S h t r s • b)
        else 0 := by
  simp only [polynomial,map_sum,map_smul]
  simp_rw [word_contractions,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  split
  · simp only [jetMap,LinearMap.sum_apply,LinearMap.smul_apply,map_smul,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  · simp

end HTProof.Pairing.Defect.Intrinsic
end
