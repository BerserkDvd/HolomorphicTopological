module

public import HTProof.Universal.IntrinsicPaired

/-!
# Normal factor of a bulk edge with intrinsic edges present

Section 7, U0. The pullback from the contracted graph uses the
original time of each bulk edge and has no intrinsic time generator.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann
variable {b p H T : ℕ}

private theorem cast_time (e : Fin m) :
    LinearMap.funLeft ℂ ℂ castDir (timeVec e : GraphDir (p+1) m H T → ℂ) =
      (timeVec e : GraphDir p m H T → ℂ) := by
  funext j
  revert j
  refine Lex.rec ?_
  intro j
  cases j <;> simp [timeVec,castDir,GraphDir.time,GraphDir.pos,Pi.single_apply]

private theorem cast_pos (v : Fin (p+1)) (a : Fin H ⊕ₗ Fin T) :
    LinearMap.funLeft ℂ ℂ castDir (posVec v a : GraphDir (p+1) m H T → ℂ) =
      Fin.lastCases (motive := fun _ : Fin (p+1) => GraphDir p m H T → ℂ)
        0 (fun i => posVec i a) v := by
  induction v using Fin.lastCases <;> funext j <;> revert j <;> refine Lex.rec ?_ <;>
    rintro (b|e) <;> simp [posVec,castDir,GraphDir.time,GraphDir.pos,Pi.single_apply]
  revert b
  refine Lex.rec ?_
  rintro ⟨v,j⟩
  simp
  split
  · apply ite_eq_left
    assumption
  · apply ite_eq_right
    assumption

theorem position (j : Fin b ↪ Fin m) (v : Fin n) (a : Fin r ⊕ₗ Fin s) :
    extLin (normalDir D j h t r s) (LinearMap.funLeft ℂ ℂ castDir (posVec (collapse D v) a)) =
      proj D m h t r s (posVec v (normal h t r s (ofLex a))) := by
  rw [← normal_forms_pos D v a,right_eq,cast_pos,cast_pos]
  cases collapse D v using Fin.lastCases with
  | last => simp
  | cast i =>
    simp only [Fin.lastCases_castSucc,posVec,extLin_single (normal_injective D j),
      extLin_single (right_inj D)]
    rfl

theorem time (j : Fin b ↪ Fin m) (i : Fin b) :
    extLin (normalDir D j h t r s) (timeVec i) = proj D m h t r s (timeVec (j i)) := by
  have ht : normalForms D m h t r s (timeVec (j i)) = proj D m h t r s (timeVec (j i)) :=
    embed_time _ _ _ _ _
  rw [← ht,right_eq,timeVec,timeVec,extLin_single (normal_injective D j),extLin_single (right_inj D)]
  rfl

def restricted (q : X n m h t r s) : GraphSpace Dᶜ.card (G.edgeSet D)ᶜ.card r s :=
  ((normalPoint D q).1,q.2 ∘ clocks D G)

theorem normal_edge (i : Fin (G.edgeSet D)ᶜ.card) (z : Fin r → ℂ)
    {q : X n m h t r s} (hq : On D q) (hp : 0 < q.2 (clocks D G i)) :
    propagatorAlong (frame D m h t r s)
      ((across h t r s).comp (G.edgeMap (clocks D G i))) z q =
      Grassmann.ext (normalDir D (clocks D G) h t r s)
        (propagatorAlong (graphFrame Dᶜ.card _ r s) ((G.contract D).anchoredEdgeMap i)
          z (restricted D G q)) := by
  have hr (v : Fin n) : (anchor _ _ r s (restricted D G q)).1 (collapse D v) = normalPos q v :=
    normal_eq D hq v
  refine prop_map _ _ _ _ _ _ hp ?_ ?_
  · simp only [anchoredEdgeMap,ContinuousLinearMap.comp_apply,edgeMap_apply,contract,
      hr]
    rfl
  rw [vecsAlong_anchored]
  simp only [vecsAlong,List.map_append,List.map_ofFn]
  let p := anchor _ _ r s (restricted D G q)
  let e := clocks D G i
  congr 1
  · congr 1
    funext a
    change proj D m h t r s ((graphFrame n m (h+r) (t+s)).symVec
      ((yD (Fin.natAdd h a) (G.edgeMap e q)).comp (G.edgeMap e))) =
      extLin (normalDir D (clocks D G) h t r s) (LinearMap.funLeft ℂ ℂ castDir
        ((graphFrame (Dᶜ.card+1) _ r s).symVec
          ((yD a ((G.contract D).edgeMap i p)).comp ((G.contract D).edgeMap i))))
    rw [G.symVec_yD,Graph.symVec_yD]
    simp only [contract,p,map_add,map_smul,map_sub,cast_time,time,position,hr]
    rfl
  · congr 1
    funext a
    change proj D m h t r s ((graphFrame n m (h+r) (t+s)).symVec
      ((sD (Fin.natAdd t a) (G.edgeMap e q)).comp (G.edgeMap e))) =
      extLin (normalDir D (clocks D G) h t r s) (LinearMap.funLeft ℂ ℂ castDir
        ((graphFrame (Dᶜ.card+1) _ r s).symVec
          ((sD a ((G.contract D).edgeMap i p)).comp ((G.contract D).edgeMap i))))
    rw [G.symVec_sD,Graph.symVec_sD]
    simp only [contract,p,map_add,map_smul,map_sub,cast_time,time,position,hr]
    rfl

end HTProof.Graph.Defect.Intrinsic
end
