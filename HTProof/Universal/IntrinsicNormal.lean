module

public import HTProof.Universal.IntrinsicPaired

/-!
# The normal factor of the propagator of a bulk edge

Layer U, for statement U0 of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`
and the defect is `ℂ^h × ℝ^t`.

The propagator of a bulk edge is, up to a sign, the product of a factor in the tangential directions
and a factor in the normal directions, at the same Schwinger time. If the vertices in `D` are on the
defect, the normal factor depends only on the normal positions of the bulk vertices. It is the
propagator in `ℂ^r × ℝ^s` of the corresponding edge of the graph `G.contract D`, in which the
vertices in `D` are contracted to one vertex at the origin (`normal_edge`).

This is an equation of forms. The differentials of the normal positions of the bulk vertices and of
the times of the bulk edges are embedded into those of all positions and times by `normalDir`. The
images of these one-forms are given in `position` and `time`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann
variable {b p H T : ℕ}

/-- The embedding `normalDir` sends the differential of a normal coordinate of the image of `v` in
the contracted graph to that of the vertex `v` itself. For `v` in `D` both are zero. -/
theorem position (j : Fin b ↪ Fin m) (v : Fin n) (a : Fin r ⊕ₗ Fin s) :
    extLin (normalDir D j h t r s) (LinearMap.funLeft ℂ ℂ castDir (posVec (collapse D v) a)) =
      proj D m h t r s (posVec v (normal h t r s (ofLex a))) := by
  rw [← normal_forms_pos D v a,right_eq,posVec_castDir,posVec_castDir]
  cases collapse D v using Fin.lastCases with
  | last => simp
  | cast i =>
    simp only [Fin.lastCases_castSucc,posVec,extLin_single (normal_injective D j),
      extLin_single (right_inj D)]
    rfl

/-- The embedding `normalDir` sends the differential of the time of the `i`-th edge of the normal
graph to that of the edge `j i`. -/
theorem time (j : Fin b ↪ Fin m) (i : Fin b) :
    extLin (normalDir D j h t r s) (timeVec i) = proj D m h t r s (timeVec (j i)) := by
  have ht : normalForms D m h t r s (timeVec (j i)) = proj D m h t r s (timeVec (j i)) :=
    embed_time _ _ _ _ _
  rw [← ht,right_eq,timeVec,timeVec,extLin_single (normal_injective D j),
    extLin_single (right_inj D)]
  rfl

/-- The normal positions of the bulk vertices and the times of the bulk edges. -/
def restricted (q : X n m h t r s) : GraphSpace Dᶜ.card (G.edgeSet D)ᶜ.card r s :=
  ((normalPoint D q).1,q.2 ∘ clocks D G)

/-- **The normal factor of the propagator of a bulk edge** is the propagator in `ℂ^r × ℝ^s` of the
corresponding edge of the contracted graph, at the same time. -/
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
    simp only [contract,p,map_add,map_smul,map_sub,timeVec_castDir,time,position,hr]
    rfl
  · congr 1
    funext a
    change proj D m h t r s ((graphFrame n m (h+r) (t+s)).symVec
      ((sD (Fin.natAdd t a) (G.edgeMap e q)).comp (G.edgeMap e))) =
      extLin (normalDir D (clocks D G) h t r s) (LinearMap.funLeft ℂ ℂ castDir
        ((graphFrame (Dᶜ.card+1) _ r s).symVec
          ((sD a ((G.contract D).edgeMap i p)).comp ((G.contract D).edgeMap i))))
    rw [G.symVec_sD,Graph.symVec_sD]
    simp only [contract,p,map_add,map_smul,map_sub,timeVec_castDir,time,position,hr]
    rfl

end HTProof.Graph.Defect.Intrinsic
end
