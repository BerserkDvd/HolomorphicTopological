module

public import HTProof.Universal.DefectCutWedge

/-!
# The number of coordinates of a contracted graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). `totalWidth` is the number of
the directions in which the vertices of a graph can be moved: `h+t` for each vertex, and `r+s` more
for each vertex which is not on the defect. Let `C` be a set of vertices of the graph `Γ`. Then the
number for `Γ`, plus the number of the directions of the contracted vertex, is the sum of the
numbers for `Γ[C]` and for `Γ(C)` (`width_balance`). For the holomorphic directions alone this
compares the powers of `π` in the measures of the three graphs (`normalization_cut`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

/-- The number of the directions in which the vertices of a graph with the vertices `D` on the
defect can be moved. -/
def totalWidth (h t r s : ℕ) := (h+t)*n + (r+s)*Dᶜ.card

/-- The number `totalWidth` is the sum of the numbers `width` of all vertices. -/
theorem width_univ : ∑ i, width D h t r s i = totalWidth D h t r s := by
  rw [width_sum,Finset.card_univ,Fintype.card_fin,show Finset.univ \ D = Dᶜ by ext; simp]
  rfl

/-- The sum of the numbers `width` over the vertices in `C` is the number `totalWidth` for the
induced graph `Γ[C]`. -/
theorem inner_width :
    ∑ i ∈ C, width D h t r s i = totalWidth (innerMarks D C) h t r s := by
  symm
  rw [← width_univ]
  refine Finset.sum_bij (fun i _ => (innerVertex C i).val) (fun i _ => (innerVertex C i).prop)
    (fun _ _ _ _ h => (innerVertex C).injective (Subtype.ext h))
    (fun i hi => ⟨(innerVertex C).symm ⟨i,hi⟩,Finset.mem_univ _,by simp⟩) ?_
  intro i _
  simp [width,innerMarks]

/-- The number `totalWidth` for the contracted graph `Γ(C)` is the sum over the vertices outside `C`
plus the number of the directions of the contracted vertex. -/
theorem outer_width :
    totalWidth (outerMarks D C) h t r s =
      (∑ i ∈ Cᶜ, width D h t r s i) + Fintype.card (Root (innerMarks D C) h t r s) := by
  rw [← width_univ,Fin.sum_univ_castSucc]
  congr 1
  · exact Finset.sum_bij (fun i _ => (outerVertex C i).val) (fun i _ => (outerVertex C i).prop)
      (fun _ _ _ _ h => (outerVertex C).injective (Subtype.ext h))
      (fun i hi => ⟨(outerVertex C).symm ⟨i,hi⟩,Finset.mem_univ _,by simp⟩)
      fun i _ => width_out i
  · simp [width,root_card,root_marked,innerMarks_nonempty]

/-- **The numbers `totalWidth` for `Γ[C]` and `Γ(C)` add up** to the number for `Γ` plus the number
of the directions of the contracted vertex. -/
theorem width_balance :
    totalWidth D h t r s + Fintype.card (Root (innerMarks D C) h t r s) =
      totalWidth (innerMarks D C) h t r s + totalWidth (outerMarks D C) h t r s := by
  rw [outer_width,← inner_width,← add_assoc,Finset.sum_add_sum_compl,width_univ]

/-- The number of the holomorphic directions in which the contracted vertex can be moved. -/
def rootH (h r : ℕ) := h + if (C ∩ D).Nonempty then 0 else r

/-- **The powers of `π`** in the measures: the quotient of those for `Γ` and `Γ[C]` is the one for
`Γ(C)`, divided by the factor for the position of the contracted vertex. -/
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
