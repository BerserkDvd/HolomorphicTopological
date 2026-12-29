module

public import HTProof.Universal.DefectTop

/-!
# Restriction of a test form to the defect

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`
and the defect is `ℂ^h × ℝ^t`.

The restriction `planeTest` of a test form to the positions on the defect is obtained by restricting
its coefficients (`includePlane`) and leaving out the terms with a normal differential
(`restrictForm`). It is again a test form: its coefficients are smooth with bounded derivatives, and
it has compact support in the position of one vertex (`plane_test`). If all vertices are on the
defect, a form and its restriction have the same image in the differentials on the configurations
(`restrict_pull`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir
variable {n m h t r s : ℕ} {D : Finset (Fin n)}

/-- A differential of a position in `ℂ^h × ℝ^t`, as a differential of a position in the bulk. -/
def tangentIndex (n h t r s : ℕ) (i : PosDir n h t) : PosDir n (h+r) (t+s) :=
  tip (ofLex i).1 h t r s (ofLex i).2

/-- Different differentials along the defect are different in the bulk. -/
theorem tangentIndex_inj : Function.Injective (tangentIndex n h t r s) := by
  intro i j he
  apply ofLex.injective
  exact Prod.ext (congrArg (fun a => (ofLex a).1) he)
    (ofLex.injective ((tangent h t r s).injective (congrArg (fun a => (ofLex a).2) he)))

/-- The restriction of a form in the differentials of the positions in the bulk to the defect: the
normal differentials are replaced by zero. -/
def restrictForm (n h t r s : ℕ) := relabel (tangentIndex n h t r s)

/-- If all vertices are on the defect, a form in the differentials of the positions and its
restriction to the defect have the same image in the differentials on the configurations. -/
theorem restrict_pull (hd : D = Finset.univ) (a : Grassmann (PosDir n (h+r) (t+s))) :
    pullForm D m h t r s a = tangentTest D m h t r s (restrictForm n h t r s a) := by
  have he : pullForm D m h t r s = (tangentTest D m h t r s).comp (restrictForm n h t r s) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    rw [Pi.basisFun_apply]
    change pullForm D m h t r s (θ j) = tangentTest D m h t r s (restrictForm n h t r s (θ j))
    revert j
    refine Lex.rec ?_
    rintro ⟨v,i⟩
    simp only [pullForm,AlgHom.comp_apply,posEmbed_θ]
    rcases split_dir i with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · have hr (l : PosDir n h t) :
          restrictForm n h t r s (θ (tangentIndex n h t r s l)) = θ l := by
        rw [restrictForm,θ,relabel_ι,θ]
        congr 1
        funext j
        simp [Pi.single_apply,tangentIndex_inj.eq_iff]
      rw [show toLex (v,tangent h t r s b) = tangentIndex n h t r s (toLex (v,toLex b)) from rfl,
        hr,tangentTest,AlgHom.comp_apply,posEmbed_θ,Grassmann.ext,← left_eq]
      simp only [θ,ExteriorAlgebra.map_apply_ι]
      exact congrArg (ExteriorAlgebra.ι ℂ)
        (embed_pos D id (Fin.castAdd r) (Fin.castAdd s) v (toLex b)).symm
    · have hz : restrictForm n h t r s (θ (toLex (v,normal h t r s b))) = 0 := by
        rw [restrictForm,θ,relabel_ι]
        convert map_zero (ExteriorAlgebra.ι ℂ (M := PosDir n h t → ℂ)) using 2
        funext j
        apply Pi.single_eq_of_ne
        exact fun h => complementary _ b (congrArg (fun a => (ofLex a).2) h)
      rw [hz,map_zero,θ,ExteriorAlgebra.map_apply_ι]
      exact (congrArg (ExteriorAlgebra.ι ℂ) (proj_normal (m := m) (h := h) (t := t) D
        (show v ∈ D from hd.symm ▸ Finset.mem_univ v) b)).trans (map_zero _)
  exact DFunLike.congr_fun he a

/-- The inclusion of the positions on the defect into the positions in the bulk, for every
vertex. -/
def includePlane (n h t r s : ℕ) : Positions n h t →L[ℝ] Positions n (h+r) (t+s) :=
  (merge Finset.univ h t r s).comp (ContinuousLinearMap.inl ℝ _ _)

/-- The restriction of a test form to the defect, as a form in the positions in `ℂ^h × ℝ^t`. -/
def planeTest (a : Probe n h t r s) : TestForm n h t :=
  fun x => restrictForm n h t r s (a.a (includePlane n h t r s x))

/-- The restriction of a test form to the defect is a test form. -/
theorem plane_test (a : Probe n h t r s) : IsTestData (planeTest a) := by
  let L := includePlane n h t r s
  have hb (I) : BoundedDerivs (Form.coeff I (planeTest a)) := by
    let c := fun J => coeff I (restrictForm n h t r s (monomial J))
    have he : Form.coeff I (planeTest a) =
        fun x => ∑ J, c J * (Form.coeff J a.a ∘ L) x := by
      funext x
      change coeff I (restrictForm n h t r s (a.a (L x))) = _
      rw [Form.eq_sum_coeff a.a (L x)]
      simp only [map_sum,map_smul,smul_eq_mul,c,mul_comm,Function.comp_apply]
    rw [he]
    exact BoundedDerivs.sum _ _ fun J _ =>
      ((show BoundedDerivs (Form.coeff J a.a) from
        ⟨a.test.1 J,a.test.2.1 J⟩).comp_linear L).const_mul _
  obtain ⟨v,K,hK,hv⟩ := a.test.2.2
  let P : Space (h+r) (t+s) →L[ℝ] Space h t :=
    (ContinuousLinearMap.fst ℝ _ ℝ).comp ((along h t r s).comp (ContinuousLinearMap.inl ℝ _ ℝ))
  refine ⟨fun i => (hb i).1,fun i => (hb i).2,v,P '' K,hK.image P.continuous,fun x hx => ?_⟩
  have hP : P (L x v) = x v := by
    apply Prod.ext <;> funext i <;> simp [P,L,includePlane,merge,along,Defect.block_apply]
  have hn : L x v ∉ K := fun h => hx ⟨_,h,hP⟩
  exact (congrArg (restrictForm n h t r s) (hv _ hn)).trans (map_zero _)

end HTProof.Graph.Defect.Intrinsic
end
