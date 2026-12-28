module

public import HTProof.Fields.DefectSubstitution
public import HTProof.Universal.DefectLetters
public import HTProof.Fields.DefectRestriction

/-!
# Restriction of an arbitrary bulk jet

Section 7, F3 and D3. Split the multi-index of a surviving letter
into its normal label and its tangential differential operator.
The two descriptions agree pointwise on the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Graph Graph.Defect
open scoped Classical
variable {h t r s : ℕ}

private theorem index_ne (i : Fin h) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd h j := by
  intro he
  have hh : i.val = h + j.val := congrArg Fin.val he
  omega

theorem index_split (p : Fin (h+r) → ℕ) :
    (Normal.indices p).Perm
      (((Normal.indices (p ∘ Fin.natAdd h)).map (Fin.natAdd h)) ++
       ((Normal.indices (p ∘ Fin.castAdd r)).map (Fin.castAdd r))) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [congrFun (Normal.counts p) i,List.count_append]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · have hz : Fin.castAdd r a ∉
        (Normal.indices (p ∘ Fin.natAdd h)).map (Fin.natAdd h) := by
      intro hm
      obtain ⟨b,_,hb⟩ := List.mem_map.mp hm
      exact index_ne a b hb.symm
    rw [List.count_eq_zero.mpr hz,zero_add,List.count_map_of_injective _ _ (Fin.castAdd_injective _ _),
      congrFun (Normal.counts _) a]
    rfl
  · have hz : Fin.natAdd h a ∉
        (Normal.indices (p ∘ Fin.castAdd r)).map (Fin.castAdd r) := by
      intro hm
      obtain ⟨b,_,hb⟩ := List.mem_map.mp hm
      exact index_ne b a hb
    rw [List.count_eq_zero.mpr hz,add_zero,List.count_map_of_injective _ _ (Fin.natAdd_injective _ _),
      congrFun (Normal.counts _) a]
    rfl

theorem normal_direction (a : Fin r) (c : ℂ) :
    (split h t r s).symm (Normal.dir a c) =
      (Pi.single (Fin.natAdd h a) c,0) := by
  change (Fin.append 0 (Pi.single a c),Fin.append 0 0) = _
  apply Prod.ext <;> ext i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [Pi.single_apply,index_ne,Fin.natAdd_inj]

theorem tangent_direction (a : Fin h) (c : ℂ) :
    pointInclusion h t r s (Pi.single a c,0) =
      (Pi.single (Fin.castAdd r a) c,0) := by
  change (Fin.append (Pi.single a c) 0,Fin.append 0 0) = _
  apply Prod.ext <;> ext i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [Pi.single_apply,(index_ne _ _).symm,Fin.castAdd_inj]

variable {f : Space (h+r) (t+s) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
include hf

theorem normal_chain (a : Fin r) :
    (Graph.Defect.holFrame (h+r) (t+s)).deriv (Fin.natAdd h a) f ∘ (split h t r s).symm =
      Normal.frame.deriv a (f ∘ (split h t r s).symm) := by
  funext x
  have hd := (((hf.differentiable (by simp) ((split h t r s).symm x)).hasFDerivAt).comp x
    (split h t r s).symm.hasFDerivAt).fderiv
  simp only [Function.comp_apply,Frame.deriv,Normal.frame,Graph.Defect.holFrame,hd,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,map_smul,normal_direction]

theorem tangent_chain (a : Fin h) :
    (Graph.Defect.holFrame (h+r) (t+s)).deriv (Fin.castAdd r a) f ∘ pointInclusion h t r s =
      (Graph.Defect.holFrame h t).deriv a (f ∘ pointInclusion h t r s) := by
  funext x
  let e := (pointInclusion h t r s).toContinuousLinearMap
  have hd := (((hf.differentiable (by simp) (e x)).hasFDerivAt).comp x e.hasFDerivAt).fderiv
  change _ = (Graph.Defect.holFrame h t).deriv a (f ∘ e) x
  simp only [Function.comp_apply,Frame.deriv,Graph.Defect.holFrame,hd,ContinuousLinearMap.comp_apply]
  simp only [map_smul,e,LinearMap.coe_toContinuousLinearMap',tangent_direction]

theorem normal_list (l : List (Fin r)) :
    letterWord (l.map (Fin.natAdd h)) f ∘ (split h t r s).symm =
      Normal.derive l (f ∘ (split h t r s).symm) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have he := ih (letter_smooth hf [Fin.natAdd h a])
    rw [show letterWord [Fin.natAdd h a] f =
      (Graph.Defect.holFrame (h+r) (t+s)).deriv (Fin.natAdd h a) f from rfl,normal_chain hf] at he
    exact he

theorem tangent_list (l : List (Fin h)) :
    letterWord (l.map (Fin.castAdd r)) f ∘ pointInclusion h t r s =
      letterWord l (f ∘ pointInclusion h t r s) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have he := ih (letter_smooth hf [Fin.castAdd r a])
    rw [show letterWord [Fin.castAdd r a] f =
      (Graph.Defect.holFrame (h+r) (t+s)).deriv (Fin.castAdd r a) f from rfl,tangent_chain hf] at he
    exact he

theorem jet_trace (p : Fin (h+r) → ℕ) (z : Space h t) :
    letterWord (Normal.indices p) f (embedPoint r s z) =
      letterWord (Normal.indices (p ∘ Fin.castAdd r))
        (Normal.trace (p ∘ Fin.natAdd h) (f ∘ (split h t r s).symm)) z := by
  let l := Normal.indices (p ∘ Fin.natAdd h)
  let q := Normal.indices (p ∘ Fin.castAdd r)
  let g := letterWord (l.map (Fin.natAdd h)) f
  have he : g ∘ pointInclusion h t r s =
      Normal.trace (p ∘ Fin.natAdd h) (f ∘ (split h t r s).symm) := by
    funext x
    exact congrFun (normal_list hf l) (x,0)
  rw [letter_perm hf (index_split p),← he]
  have ht := congrFun (tangent_list (letter_smooth hf (l.map (Fin.natAdd h))) q) z
  simp only [letterWord,List.foldl_append]
  exact ht

end HTProof.Pairing.Defect
end
