module

public import HTProof.Fields.IntrinsicJoinedSign

/-!
# Bulk counts on either side of a mixed cut

Section 7, D3. The quotient inherits the exterior bulk edges and
has an extra bulk vertex precisely when the cluster is unmarked.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Koszul Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D C : Finset (Fin n)) (B : Graph n m) (F : Finset (Fin m))

theorem free_inside :
    (Graph.Defect.innerMarks D C)ᶜ.card = (C \ D).card := by
  have h := Finset.card_add_card_compl (Graph.Defect.innerMarks D C)
  rw [mark_inside,Fintype.card_fin] at h
  have := Finset.card_sdiff_add_card_inter C D
  omega

theorem free_outside :
    (Graph.Defect.outerMarks D C)ᶜ.card =
      (Cᶜ \ D).card + if (C ∩ D).Nonempty then 0 else 1 := by
  have h := Finset.card_add_card_compl (Graph.Defect.outerMarks D C)
  rw [mark_outside,Fintype.card_fin] at h
  have := Finset.card_sdiff_add_card_inter Cᶜ D
  by_cases hu : (C ∩ D).Nonempty <;> simp only [hu,↓reduceIte] at h ⊢ <;> omega

theorem free_total : Dᶜ.card = (C \ D).card + (Cᶜ \ D).card := by
  have h := Finset.card_add_card_compl D
  rw [mark_total D C] at h
  have h₁ := Finset.card_sdiff_add_card_inter C D
  have h₂ := Finset.card_sdiff_add_card_inter Cᶜ D
  have h₃ := Finset.card_add_card_compl C
  omega

theorem bulk_total :
    Fᶜ.card = (innerSpecies B F C)ᶜ.card + (outerSpecies B F C)ᶜ.card := by
  have hi : (innerSpecies B F C)ᶜ.card = ((B.edgeSet C) \ F).card := by
    refine Finset.card_bij (fun j _ => (B.innerEdge C j).val) ?_
      (fun _ _ _ _ he => (B.innerEdge C).injective (Subtype.ext he)) ?_
    · intro i hi
      exact Finset.mem_sdiff.mpr ⟨(B.innerEdge C i).prop,by simpa [innerSpecies] using hi⟩
    · intro i hi
      refine ⟨(B.innerEdge C).symm ⟨i,(Finset.mem_sdiff.mp hi).1⟩,?_,by simp⟩
      simp [innerSpecies,(Finset.mem_sdiff.mp hi).2]
  have ho : (outerSpecies B F C)ᶜ.card = ((B.edgeSet C)ᶜ \ F).card := by
    refine Finset.card_bij (fun j _ => (B.outerEdge C j).val) ?_
      (fun _ _ _ _ he => (B.outerEdge C).injective (Subtype.ext he)) ?_
    · intro i hi
      exact Finset.mem_sdiff.mpr ⟨(B.outerEdge C i).prop,by simpa [outerSpecies] using hi⟩
    · intro i hi
      refine ⟨(B.outerEdge C).symm ⟨i,(Finset.mem_sdiff.mp hi).1⟩,?_,by simp⟩
      simp [outerSpecies,(Finset.mem_sdiff.mp hi).2]
  rw [hi,ho,free_total F (B.edgeSet C)]

theorem profile_parts :
    ∑ i ∈ C, profile D h t r s i =
      (h+t)*(C ∩ D).card + (h+r+(t+s))*(C \ D).card := by
  have h := Finset.card_sdiff_add_card_inter C D
  rw [profile_card,← h]
  ring

theorem suspended_parts :
    ∑ e ∈ B.edgeSet C, suspended F h t r s e =
      (h+t+1)*(B.edgeSet C).card + (r+s)*(innerSpecies B F C)ᶜ.card := by
  rw [cut_sum,innerDegree]
  ring

end HTProof.Pairing.Defect.Intrinsic
end
