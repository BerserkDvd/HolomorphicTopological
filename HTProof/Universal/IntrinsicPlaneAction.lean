module

public import HTProof.Universal.IntrinsicPureLimit
public import HTProof.Universal.DefectCutAction

/-!
# Momentum variables of a purely intrinsic insertion

Section 7, U8(d). Extending a tangential momentum word by the coordinate
inclusion gives exactly the action of the word on the restricted scalar
test. The marked volume restricts to the intrinsic volume.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Grassmann
variable {n h t r s : ℕ}

def extendIndex (r : ℕ) (i : Fin n × Fin h) : Fin n × Fin (h+r) :=
  (i.1,Fin.castAdd r i.2)

theorem restrict_volume (v : Fin n) :
    restrictForm n h t r s (rootVolume v h t r s) = fullVolume v h t := by
  have he : (restrictForm n h t r s).comp (pushTip v h t r s) = Grassmann.ext (fullTip v h t) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun i => ?_)
    rw [Pi.basisFun_apply]
    change restrictForm n h t r s (pushTip v h t r s (θ i)) =
      Grassmann.ext (fullTip v h t) (θ i)
    rw [pushTip,ext_θ tip_inj,ext_θ (fullTip_inj _),restrictForm,θ,relabel_ι,θ]
    congr 1
    funext j
    change (Pi.single (tangentIndex n h t r s (fullTip v h t i)) 1 : PosDir n (h+r) (t+s) → ℂ)
      (tangentIndex n h t r s j) = (Pi.single (fullTip v h t i) 1 : PosDir n h t → ℂ) j
    simp [Pi.single_apply,tangentIndex_inj.eq_iff]
  exact DFunLike.congr_fun he (Grassmann.monomial Finset.univ)

theorem plane_word {f : Positions n (h+r) (t+s) → ℂ} (hf : BoundedDerivs f)
    (l : List (Fin n × Fin h)) :
    positionWord l (f ∘ includePlane n h t r s) =
      positionWord (l.map (extendIndex r)) f ∘ includePlane n h t r s := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    let A := includePlane n h t r s
    have hw : wirt i.1 i.2 (f ∘ A) = wirt i.1 (Fin.castAdd r i.2) f ∘ A := by
      funext x
      have hd := ((hf.1.differentiable (by simp) (A x)).hasFDerivAt.comp x A.hasFDerivAt).fderiv
      have hA (c : ℂ) : A (Pi.single i.1 (Pi.single i.2 c,0)) =
          Pi.single i.1 (Pi.single (Fin.castAdd r i.2) c,0) := merge_tangent _ i.1 i.2 c
      simp only [wirt,hd,ContinuousLinearMap.comp_apply,hA,Function.comp_apply]
    change positionWord l (wirt i.1 i.2 (f ∘ A)) =
      positionWord (l.map (extendIndex r)) (wirt i.1 (Fin.castAdd r i.2) f) ∘ A
    rw [hw]
    exact ih (hf.positionWord [(i.1,Fin.castAdd r i.2)])

open MvPolynomial

theorem plane_action (a : Probe n h t r s) (P : MvPolynomial (Fin n × Fin h) ℂ) :
    action a (rename (extendIndex r) P) = bulkAction (a.scalar ∘ includePlane n h t r s) P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | monomial d c =>
    rw [show MvPolynomial.monomial d c = c • MvPolynomial.monomial d (1 : ℂ) by
      rw [← map_smul,smul_eq_mul,mul_one],map_smul,map_smul,map_smul,← variablesOf_list,
      rename_variablesOf,action_word,bulkAction_word (a.bounded.comp_linear _),plane_word a.bounded]
    simp only [Function.comp_apply,includePlane,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply,merge_diagonal]

theorem extend_allowed (D : Finset (Fin n)) (P : MvPolynomial (Fin n × Fin h) ℂ) :
    rename (extendIndex r) P ∈ allowedSpan D h r := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | monomial d c =>
    rw [show MvPolynomial.monomial d c = c • MvPolynomial.monomial d (1 : ℂ) by
      rw [← map_smul,smul_eq_mul,mul_one],map_smul,← variablesOf_list,rename_variablesOf]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,?_,rfl⟩)
    intro i hi _
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact j.2.isLt

end HTProof.Graph.Defect.Intrinsic
end
