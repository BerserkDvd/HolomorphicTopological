module

public import HTProof.Analysis.GrassmannProject
public import HTProof.Analysis.TopWedge
public import HTProof.Universal.DefectInclusion

/-!
# The order of the differentials if all vertices are on the defect

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

The map `leftDir` includes the differentials of the tangential positions of all vertices and of the
Schwinger times into the differentials on the configurations with the vertices in `D` on the defect.
It preserves the order (`left_mono`). If all vertices are on the defect, it is a bijection
(`left_onto`). So the coefficient of all differentials does not change under this inclusion, and
there is no sign (`left_top`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir
variable {n m h t r s : ℕ} {D : Finset (Fin n)}

/-- The inclusion of the differentials of the tangential positions and of the times preserves the
order. -/
theorem left_mono : StrictMono (leftDir D m h t r s) := by
  intro a b hab
  rcases GraphDir.cases a with ⟨i,c,rfl⟩|⟨i,rfl⟩ <;>
    rcases GraphDir.cases b with ⟨j,d,rfl⟩|⟨j,rfl⟩
  · rcases lt_trichotomy i j with h|rfl|h
    · exact Sum.Lex.inl (Prod.Lex.left _ _ h)
    · have hcd : c < d := by
        by_contra! h'
        rcases h'.eq_or_lt with rfl|h''
        · exact (lt_irrefl _ hab).elim
        · exact (not_lt.mpr (le_of_lt (Sum.Lex.inl (Prod.Lex.right _ h'')))) hab
      cases hcd with
      | inl h => exact Sum.Lex.inl (Prod.Lex.right _ (Sum.Lex.inl h))
      | inr h => exact Sum.Lex.inl (Prod.Lex.right _ (Sum.Lex.inr h))
      | sep => exact Sum.Lex.inl (Prod.Lex.right _ (Sum.Lex.sep _ _))
    · exact False.elim (not_lt.mpr (le_of_lt (Sum.Lex.inl (Prod.Lex.left _ _ h))) hab)
  · exact Sum.Lex.sep _ _
  · exact False.elim (not_lt.mpr (le_of_lt (Sum.Lex.sep _ _)) hab)
  · exact Sum.Lex.inr (show i < j by simpa [GraphDir.time] using hab)

/-- If all vertices are on the defect, there are no other differentials than those of the tangential
positions and of the times. -/
theorem left_onto (hd : D = Finset.univ) : Function.Surjective (leftDir D m h t r s) := by
  rintro ⟨j,hj⟩
  rcases GraphDir.cases j with ⟨v,i,rfl⟩|⟨e,rfl⟩
  · rcases split_dir i with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact ⟨pos v (toLex a),Subtype.ext rfl⟩
    · exact (hj v (hd.symm ▸ Finset.mem_univ _) b rfl).elim
  · exact ⟨GraphDir.time e,Subtype.ext rfl⟩

/-- If all vertices are on the defect, the coefficient of all differentials of a form in the
tangential positions and the times is the same before and after the inclusion. -/
theorem left_top (hd : D = Finset.univ) (a : Grassmann (GraphDir n m h t)) :
    coeff Finset.univ (ExteriorAlgebra.map (tangentForms D m h t r s) a) =
      coeff Finset.univ a := by
  let f : GraphDir n m h t ↪ Dir D m h t r s := ⟨_,left_inj D⟩
  let φ := ExteriorAlgebra.map (tangentForms D m h t r s)
  have hf : StrictMono f := left_mono
  have hθ (i) : φ (θ i) = θ (f i) := by
    unfold φ
    rw [left_eq]
    exact ext_θ (left_inj D) _
  have hm (I : Finset (GraphDir n m h t)) : φ (monomial I) = monomial (I.map f) := by
    rw [monomial_sorted,monomial_sorted,← (hf.strictMonoOn (s := I)).map_finsetSort,
      map_list_prod,List.map_map,List.map_map]
    exact congrArg List.prod (List.map_congr_left (fun i _ => hθ i))
  have htop : Finset.univ.map f = Finset.univ := by
    ext j
    obtain ⟨i,hi⟩ := left_onto hd j
    exact iff_of_true (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
      (Finset.mem_univ _)
  have he : coeff Finset.univ ∘ₗ φ.toLinearMap = coeff Finset.univ := by
    apply monomial.ext
    intro I
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,hm]
    conv_lhs => arg 1; rw [← htop]
    simp [coeff,Finsupp.single_apply]
  exact DFunLike.congr_fun he a

end HTProof.Graph.Defect.Intrinsic
end
