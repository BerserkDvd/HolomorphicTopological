module

public import HTProof.Fields.IntrinsicPlaneSymbol

/-!
# Only intrinsic letters can pair in the autonomous defect theory
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 135000
open MvPolynomial Graph Graph.Defect TensorProduct Marked Operator JetWord Koszul
open Graph.Defect.Intrinsic (extendIndex planePoly purePoly)
variable {n m k l h t r s : ℕ} {ι κ : Type}

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  {w : Fin l → Fin (n+1)} (a : Fin l → Label ι κ r) (p : Matching w)

theorem plane_odd :
    oddPlaces (Sum.elim G.odd A.odd) (Prod.fst ∘ asJet ∘ a) =
      oddPlaces (theory G.odd A r).odd a := by
  ext i
  simp only [oddPlaces,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
  cases a i <;> rfl

theorem plane_wick (hc : colors Finset.univ w (Prod.fst ∘ asJet ∘ a) p = Finset.univ) :
    wickFactor (oddPlaces (Sum.elim G.odd A.odd) (Prod.fst ∘ asJet ∘ a))
        (pair G A Finset.univ w (Prod.fst ∘ asJet ∘ a)) p =
      wickFactor (oddPlaces (theory G.odd A r).odd a) ((theory G.odd A r).fields.coeff a) p := by
  rw [plane_odd,wickFactor,wickFactor]
  congr 1
  refine Finset.prod_congr rfl fun e he => ?_
  obtain ⟨i,rfl⟩ := label_surj p e he
  have hv : i ∈ colors Finset.univ w (Prod.fst ∘ asJet ∘ a) p := by rw [hc]; exact Finset.mem_univ _
  simp only [colors,intrinsicEdge,Function.comp_apply] at hv
  cases hi : a (ofLex (label p i)).1 <;> cases hj : a (ofLex (label p i)).2 <;>
    simp [hi,hj,asJet,pair,Fields.coeff,PairingData.fields,theory,internal] at hv ⊢

variable (hw : wickFactor (oddPlaces (theory G.odd A r).odd a)
    ((theory G.odd A r).fields.coeff a) p ≠ 0)
include hw

theorem plane_endpoints (e : Edge l) (he : e ∈ p.val) :
    (a (ofLex e).1).isRight ∧ (a (ofLex e).2).isRight := by
  have hp := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw)) e he
  simp only [Fields.coeff,PairingData.fields] at hp
  cases hi : a (ofLex e).1 <;> cases hj : a (ofLex e).2 <;> simp [hi,hj,theory] at hp ⊢

theorem plane_colors :
    colors Finset.univ w (Prod.fst ∘ asJet ∘ a) p = Finset.univ := by
  ext i
  have he := plane_endpoints G A a p hw _ (label_mem p i)
  have hh (v : Label ι κ r) : (asJet v).1.isRight = v.isRight := by cases v <;> rfl
  simp [colors,intrinsicEdge,internal,hh,he.1,he.2]

theorem normal_zero (i : Fin l) (hi : i ∉ unused p) : (asJet (a i)).2 = 0 := by
  simp only [unused,Finset.mem_filter,Finset.mem_univ,true_and] at hi
  push Not at hi
  obtain ⟨e,he,hi⟩ := hi
  have hh := plane_endpoints G A a p hw e he
  have hr : (a i).isRight := by
    simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact hh.1
    · exact hh.2
  cases h : a i <;> simp [h,asJet] at hr ⊢

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
