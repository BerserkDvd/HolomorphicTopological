module

public import HTProof.Universal.IntrinsicPolynomial
public import HTProof.Universal.DefectBulkLimit

/-!
# Orientation on a wholly intrinsic cluster

Section 7, U8(d). When every vertex is marked, the surviving ambient
generators are precisely the tangent generators in their original order.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir
variable {n m h t r s : ℕ} {D : Finset (Fin n)}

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

theorem left_onto (hd : D = Finset.univ) : Function.Surjective (leftDir D m h t r s) := by
  rintro ⟨j,hj⟩
  rcases GraphDir.cases j with ⟨v,i,rfl⟩|⟨e,rfl⟩
  · rcases split_dir i with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact ⟨pos v (toLex a),Subtype.ext rfl⟩
    · exact (hj v (hd.symm ▸ Finset.mem_univ _) b rfl).elim
  · exact ⟨GraphDir.time e,Subtype.ext rfl⟩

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
