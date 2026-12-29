module

public import HTProof.Analysis.GrassmannProject
public import HTProof.Universal.DefectInclusion

/-!
# The restriction of a form in the positions to the defect

Layer U, for statement U8 of `SPEC.md` with a defect (section 7). The test form of a graph is a form
in the positions of all its vertices as points of the bulk. It is restricted to the positions with
the vertices `D` on the defect (`pullForm`). So the normal differentials of these vertices become
zero, and the tangential differentials of all vertices and the normal differentials of the vertices
in the bulk remain. The restriction of a monomial in the differentials is the product of a form in
the tangential ones and a form in the normal ones (`decompose`).

The coefficients of the test form are functions of all positions and are not split.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n : ℕ} (D : Finset (Fin n)) (m h t r s : ℕ)

/-- The restriction of a form in the positions in the bulk to the positions with the vertices `D` on
the defect, as a form in the remaining differentials of the positions and in those of the times. -/
def pullForm : Grassmann (PosDir n (h+r) (t+s)) →ₐ[ℂ] Grassmann (Dir D m h t r s) :=
  (ExteriorAlgebra.map (proj D m h t r s)).comp posEmbed

/-- A form in the tangential positions of all vertices, as a form in the remaining differentials. -/
def tangentTest : Grassmann (PosDir n h t) →ₐ[ℂ] Grassmann (Dir D m h t r s) :=
  (Grassmann.ext (leftDir D m h t r s)).comp posEmbed

/-- A form in the normal positions of the vertices in the bulk, as a form in the remaining
differentials. -/
def normalTest : Grassmann (PosDir Dᶜ.card r s) →ₐ[ℂ] Grassmann (Dir D m h t r s) :=
  (Grassmann.ext (rightDir D m h t r s)).comp posEmbed

/-- The restriction of the differential of one coordinate is zero, a tangential differential, or a
normal differential of a vertex in the bulk. -/
theorem generator (u : PosDir n (h+r) (t+s)) :
    pullForm D m h t r s (θ u) = 0 ∨
    (∃ i, pullForm D m h t r s (θ u) = tangentTest D m h t r s (θ i)) ∨
    (∃ j, pullForm D m h t r s (θ u) = normalTest D m h t r s (θ j)) := by
  revert u
  refine Lex.rec ?_
  rintro ⟨v,a⟩
  simp only [pullForm,AlgHom.comp_apply,posEmbed_θ]
  rcases split_dir (h := h) (t := t) (r := r) (s := s) a with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · refine .inr (.inl ⟨toLex (v,toLex i),?_⟩)
    rw [tangentTest,AlgHom.comp_apply,posEmbed_θ,Grassmann.ext,← left_eq]
    simp only [θ,ExteriorAlgebra.map_apply_ι]
    exact congrArg (ExteriorAlgebra.ι ℂ)
      (embed_pos D id (Fin.castAdd r) (Fin.castAdd s) v (toLex i)).symm
  · by_cases hv : v ∈ D
    · rw [θ,ExteriorAlgebra.map_apply_ι]
      exact .inl ((congrArg (ExteriorAlgebra.ι ℂ) (proj_normal (m := m) (h := h) (t := t) D hv j)).trans (map_zero _))
    obtain ⟨w,hw⟩ := (outerVertex D).surjective ⟨v,Finset.mem_compl.mpr hv⟩
    have he : (outerVertex D w).val = v := congrArg Subtype.val hw
    refine .inr (.inr ⟨toLex (w,toLex j),?_⟩)
    rw [normalTest,AlgHom.comp_apply,posEmbed_θ,Grassmann.ext,← right_eq,← he]
    simp only [θ,ExteriorAlgebra.map_apply_ι]
    exact congrArg (ExteriorAlgebra.ι ℂ)
      (embed_pos D (fun a => (outerVertex D a).val) (Fin.natAdd h) (Fin.natAdd t) w (toLex j)).symm

/-- The map `tangentTest` commutes with the involution which multiplies a form of degree `k` by
`(-1)^k`. -/
theorem involute_tangent (x : Grassmann (PosDir n h t)) :
    involute (tangentTest D m h t r s x) = tangentTest D m h t r s (involute x) := by
  have he : involute.comp (tangentTest D m h t r s) =
      (tangentTest D m h t r s).comp involute := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ (PosDir n h t)).ext fun i => ?_)
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,AlgHom.comp_apply,Pi.basisFun_apply]
    have hn {α : Type} [LinearOrder α] (j : α) : involute (θ j) = -θ j :=
      CliffordAlgebra.involute_ι _
    change involute (tangentTest D m h t r s (θ i)) = tangentTest D m h t r s (involute (θ i))
    rw [hn i,map_neg,tangentTest,AlgHom.comp_apply,posEmbed_θ,ext_θ (left_inj D),hn]
  exact DFunLike.congr_fun he x

/-- **The restriction of a monomial in the differentials** is the product of a form in the
tangential differentials and a form in the normal ones. -/
theorem decompose (M : Finset (PosDir n (h+r) (t+s))) :
    ∃ x y, pullForm D m h t r s (monomial M) =
      tangentTest D m h t r s x * normalTest D m h t r s y := by
  rw [monomial_eq_prod_θ M rfl,List.ofFn_eq_map,map_list_prod,List.map_map]
  generalize List.finRange M.card = l
  induction l with
  | nil => exact ⟨1,1,by simp⟩
  | cons i l ih =>
    obtain ⟨x,y,he⟩ := ih
    rw [List.map_cons,List.prod_cons,he]
    simp only [Function.comp_apply]
    rcases generator D m h t r s (M.orderEmbOfFin rfl i) with hz | ⟨a,ha⟩ | ⟨b,hb⟩
    · exact ⟨0,0,by simp [hz]⟩
    · exact ⟨θ a * x,y,by rw [ha,map_mul,mul_assoc]⟩
    · refine ⟨involute x,θ b * y,?_⟩
      rw [hb,map_mul,← mul_assoc,normalTest,AlgHom.comp_apply,posEmbed_θ,ext_θ (right_inj D),
        θ_mul,involute_tangent,mul_assoc]

end HTProof.Graph.Defect
end
