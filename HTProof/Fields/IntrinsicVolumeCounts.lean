module

public import HTProof.Fields.IntrinsicJoinedSign

/-!
# The numbers of vertices and edges of `Γ[C]` and of `Γ(C)`

Layer F, for statement D8 of `SPEC.md`, section 7. Let `C` be a set of vertices of a graph `Γ` with
bulk and defect vertices. The graph `Γ[C]` on `C` and the contracted graph `Γ(C)` inherit the kinds
of the vertices and edges. The new vertex of `Γ(C)` is on the defect if a vertex in `C` is on the
defect, and in the bulk if not.

This file counts the bulk vertices (`free_inside`, `free_outside`, `free_total`) and the bulk edges
(`bulk_total`) of the two graphs. It computes the sum of the dimensions of the positions of the
vertices in `C` (`profile_parts`). It also computes the sum of the numbers `p+1` for the defect
edges and `d+1` for the bulk edges in `C`, with the dimensions `p` of the defect and `d` of the bulk
(`suspended_parts`). They have the parities of the degrees of the propagators. All these numbers
enter the signs of the graphs.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Koszul Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D C : Finset (Fin n)) (B : Graph n m) (F : Finset (Fin m))

/-- The number of the bulk vertices of `Γ[C]`. -/
theorem free_inside :
    (Graph.Defect.innerMarks D C)ᶜ.card = (C \ D).card := by
  have h := Finset.card_add_card_compl (Graph.Defect.innerMarks D C)
  rw [mark_inside,Fintype.card_fin] at h
  have := Finset.card_sdiff_add_card_inter C D
  omega

/-- The number of the bulk vertices of `Γ(C)`. The new vertex is one of them if no vertex in `C` is
on the defect. -/
theorem free_outside :
    (Graph.Defect.outerMarks D C)ᶜ.card =
      (Cᶜ \ D).card + if (C ∩ D).Nonempty then 0 else 1 := by
  have h := Finset.card_add_card_compl (Graph.Defect.outerMarks D C)
  rw [mark_outside,Fintype.card_fin] at h
  have := Finset.card_sdiff_add_card_inter Cᶜ D
  by_cases hu : (C ∩ D).Nonempty <;> simp only [hu,↓reduceIte] at h ⊢ <;> omega

/-- The bulk vertices of `Γ` are those in `C` and those outside `C`. -/
theorem free_total : Dᶜ.card = (C \ D).card + (Cᶜ \ D).card := by
  have h := Finset.card_add_card_compl D
  rw [mark_total D C] at h
  have h₁ := Finset.card_sdiff_add_card_inter C D
  have h₂ := Finset.card_sdiff_add_card_inter Cᶜ D
  have h₃ := Finset.card_add_card_compl C
  omega

/-- The number of the bulk edges of `Γ` is the sum of those of `Γ[C]` and of `Γ(C)`. -/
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

/-- The sum of the dimensions of the positions of the vertices in `C`: `h+t` for a vertex on the
defect and `h+r+(t+s)` for a vertex in the bulk. -/
theorem profile_parts :
    ∑ i ∈ C, width D h t r s i =
      (h+t)*(C ∩ D).card + (h+r+(t+s))*(C \ D).card := by
  have h := Finset.card_sdiff_add_card_inter C D
  rw [width_sum,← h]
  ring

/-- The sum of the numbers `h+t+1` for the defect edges in `C` and `h+r+(t+s)+1` for the bulk edges
in `C`. They have the parities of the degrees of the propagators. -/
theorem suspended_parts :
    ∑ e ∈ B.edgeSet C, suspended F h t r s e =
      (h+t+1)*(B.edgeSet C).card + (r+s)*(innerSpecies B F C)ᶜ.card := by
  rw [cut_sum,innerDegree]
  ring

end HTProof.Pairing.Defect.Intrinsic
end
