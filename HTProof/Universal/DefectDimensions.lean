module

public import HTProof.Universal.DefectCutWedge

/-!
# Additivity of position dimensions under contraction

Section 7, U8(d). The double-counted vertex carries precisely the
tangential volume when the cluster meets the defect. This also gives
the normalization of the local insertion.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

def totalWidth (h t r s : ℕ) := (h+t)*n + (r+s)*Dᶜ.card

theorem width_univ : ∑ i, width D h t r s i = totalWidth D h t r s := by
  rw [width_sum,Finset.card_univ,Fintype.card_fin,show Finset.univ \ D = Dᶜ by ext; simp]
  rfl

theorem inner_width :
    ∑ i ∈ C, width D h t r s i = totalWidth (innerMarks D C) h t r s := by
  symm
  rw [← width_univ]
  refine Finset.sum_bij (fun i _ => (innerVertex C i).val) (fun i _ => (innerVertex C i).prop)
    (fun _ _ _ _ h => (innerVertex C).injective (Subtype.ext h))
    (fun i hi => ⟨(innerVertex C).symm ⟨i,hi⟩,Finset.mem_univ _,by simp⟩) ?_
  intro i _
  simp [width,innerMarks]

theorem outer_width :
    totalWidth (outerMarks D C) h t r s =
      (∑ i ∈ Cᶜ, width D h t r s i) + Fintype.card (Root (innerMarks D C) h t r s) := by
  rw [← width_univ,Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_bij (fun i _ => (outerVertex C i).val) (fun i _ => (outerVertex C i).prop)
      (fun _ _ _ _ h => (outerVertex C).injective (Subtype.ext h))
      (fun i hi => ⟨(outerVertex C).symm ⟨i,hi⟩,Finset.mem_univ _,by simp⟩) ?_
    intro i _
    simp only [width,outer_cast,innerMarks,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  · simp [width,root_card,root_marked,innerMarks_nonempty]

theorem width_balance :
    totalWidth D h t r s + Fintype.card (Root (innerMarks D C) h t r s) =
      totalWidth (innerMarks D C) h t r s + totalWidth (outerMarks D C) h t r s := by
  rw [outer_width,← inner_width,← add_assoc,Finset.sum_add_sum_compl,width_univ]

def rootH (h r : ℕ) := h + if (C ∩ D).Nonempty then 0 else r

theorem normalization_cut :
    normalization D h r / normalization (innerMarks D C) h r =
      normalization (outerMarks D C) h r / vertexFactor (rootH D C h r) := by
  rw [div_eq_div_iff (normalization_ne _) (vertexFactor_ne _)]
  have hw : (h*n + r*Dᶜ.card) + rootH D C h r =
      (h*(Cᶜ.card+1) + r*(outerMarks D C)ᶜ.card) + (h*C.card + r*(innerMarks D C)ᶜ.card) := by
    simpa only [rootH,totalWidth,root_card,innerMarks_nonempty,add_zero,add_comm]
      using width_balance (h := h) (r := r) (t := 0) (s := 0) D C
  simp only [normalization,vertexFactor,mul_one,← Complex.ofReal_mul,
    ← Real.rpow_add Real.pi_pos,← neg_add,← Nat.cast_add,hw]

end HTProof.Graph.Defect
end
