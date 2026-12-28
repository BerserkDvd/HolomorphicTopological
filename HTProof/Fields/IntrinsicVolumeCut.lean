module

public import HTProof.Fields.IntrinsicVolumeDescent
public import HTProof.Fields.IntrinsicJetSurvivors
public import HTProof.Fields.IntrinsicSelected

/-!
# Evaluating proper cuts by the positive-scale two-species amplitude
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 180000
open Graph Graph.Defect.Intrinsic Operator JetWord TensorProduct Koszul
variable {n m h t r s k : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (D C : Finset (Fin (n+1))) (hc : 0 < r+s)
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (z : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ)
  (c : Fin (n+1) → R) (L : ℝ)


variable (x : Inside (JetWord.owner z) C)

def residualJets :=
  Transfer.first D C x (JetWord.labels z) t hc (tensorJets (jets z))

def residualInput (b : R) :=
  exteriorCrossing C u (rootDegree D C h t r s) •
    amplitude G A φ ℏ L (Graph.Defect.outerMarks D C)
      (collect (degree (Sum.elim G.odd A.odd) ∘ z) u c Cᶜ * b)
      (Graph.collapse C ∘ freeOwner x.val) (JetWord.labels z ∘ freeLabel x.val)
      (residualJets (t := t) D C hc z x)

variable (hm : D.Nonempty) (hp : C ≠ Finset.univ)
  (hd : 0 < h+t) (hL : 0 < L) (hz : Confined D (JetWord.owner z) (JetWord.labels z))
include hm hp hd hL hz

theorem exteriorMap_eq (hx : firstActive C x) (b : R) :
    exteriorMap D C hc G A φ ℏ z u c L x b = residualInput D C hc G A φ ℏ z u c L x b := by
  rw [exteriorMap,LinearMap.sum_apply,residualInput,amplitude,LinearMap.sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [matching_eq]
  split
  · rename_i hy
    have h := Transfer.cut_joined φ D C hc x y (JetWord.labels z) hm hp hd hL hz
      (outerCoefficient D C G A ℏ z u c x y b) (tensorJets (jets z)) hx.1
      ((active_joined C x y).mpr ⟨hx,hy.1⟩) (by rw [← final_count]; exact hy.2)
    rw [outerMap,LinearMap.comp_apply,matchingMap]
    rw [h]
    simp only [outerCoefficient,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      TensorProduct.tmul_smul,mul_comm _ (exteriorCrossing _ _ _),mul_smul,residualJets]
    rfl
  · rw [LinearMap.zero_apply,smul_zero]

theorem selected_amplitudes :
    selected D C hc G A φ ℏ z u c L =
      ∑ x : Inside (JetWord.owner z) C, if firstActive C x then
        residualInput D C hc G A φ ℏ z u c L x (innerCoefficient D C G A ℏ z u c x)
        else 0 := by
  rw [← remaining_selected _ _ _ _ _ _ _ _ _ _ _ hz,remaining]
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · exact exteriorMap_eq _ _ _ _ _ _ _ _ _ _ _ x hm hp hd hL hz (by assumption) _
  · rfl

end HTProof.Pairing.Defect.Intrinsic.Volume
end
