module

public import HTProof.Universal.DefectInduced

/-!
# The propagators of an induced graph as forms for the whole graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The vertices in `D` lie on the
defect, and `C` is a set of vertices. An edge is in `C` if both its ends are. The positions of the
vertices in `C` and the Schwinger times of the edges in `C` are a configuration of the graph induced
on `C` (`subpoint`). The one-forms for the induced graph are one-forms for the whole graph
(`innerForms`), and this inclusion commutes with the restriction to the defect
(`innerForms_single`).

The difference of the positions along an edge in `C` is the same in both graphs (`subpoint_edge`).
So the restricted propagator of such an edge is the image of the restricted propagator in the
induced graph (`inner_prop`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

/-- The positions of the vertices in `C` and the times of the edges in `C`, as a configuration of
the induced graph. -/
def subpoint (q : X n m h t r s) : X C.card (G.edgeSet C).card h t r s :=
  (fun i => q.1 (innerVertex C i),fun j => q.2 (G.innerEdge C j))

/-- If the vertices in `D` lie on the defect, so do the vertices `innerMarks D C` of the induced
graph. -/
theorem subpoint_on {q : X n m h t r s} (hq : On D q) :
    On (innerMarks D C) (subpoint G C q) :=
  fun _ hi => hq _ (Finset.mem_filter.mp hi).2

/-- The differential of the whole graph which corresponds to the differential `j` of a position or a
time of the induced graph, as a vector of coefficients. -/
def innerVector (h t r s : ℕ) (j : J C.card (G.edgeSet C).card h t r s) :
    J n m h t r s → ℂ :=
  match ofLex j with
  | .inl a => posVec (innerVertex C (ofLex a).1) (ofLex a).2
  | .inr e => timeVec (G.innerEdge C e)

/-- The linear map from the one-forms for the induced graph to those for the whole graph, where in
both graphs the normal differentials of the vertices on the defect are zero. -/
def innerForms (h t r s : ℕ) :
    (Dir (innerMarks D C) (G.edgeSet C).card h t r s → ℂ) →ₗ[ℂ] (Dir D m h t r s → ℂ) :=
  ∑ k : Dir (innerMarks D C) (G.edgeSet C).card h t r s,
    (LinearMap.proj k : (_ → ℂ) →ₗ[ℂ] ℂ).smulRight
      (proj D m h t r s (innerVector G C h t r s k.val))

/-- The inclusion of the one-forms commutes with the restriction to the defect. -/
theorem innerForms_single (j : J C.card (G.edgeSet C).card h t r s) :
    innerForms D G C h t r s (proj (innerMarks D C) _ h t r s (Pi.single j 1)) =
    proj D m h t r s (innerVector G C h t r s j) := by
  by_cases hj : Kept (innerMarks D C) j
  · rw [innerForms,LinearMap.sum_apply,Finset.sum_eq_single (⟨j,hj⟩ : Dir (innerMarks D C)
      (G.edgeSet C).card h t r s)]
    · simp [proj]
    · intro k _ hk
      have he : k.val ≠ j := fun h => hk (Subtype.ext h)
      simp [proj,Pi.single_eq_of_ne he]
    · simp
  · unfold Kept at hj
    push Not at hj
    obtain ⟨i,hi,a,rfl⟩ := hj
    rw [show (Pi.single (pos i (normal h t r s a)) 1 :
        J C.card (G.edgeSet C).card h t r s → ℂ) = posVec i (normal h t r s a) from rfl,
      proj_normal _ hi,map_zero]
    exact (proj_normal D (Finset.mem_filter.mp hi).2 a).symm

/-- The differential of the time of an edge of the induced graph is mapped to that of the same
edge. -/
theorem innerForms_time (e : Fin (G.edgeSet C).card) :
    innerForms D G C h t r s (proj (innerMarks D C) _ h t r s (timeVec e)) =
    proj D m h t r s (timeVec (G.innerEdge C e)) :=
  innerForms_single D G C (time e)

/-- The differential of a position of a vertex of the induced graph is mapped to that of the same
vertex. -/
theorem innerForms_pos (v : Fin C.card) (i : Fin (h+r) ⊕ₗ Fin (t+s)) :
    innerForms D G C h t r s (proj (innerMarks D C) _ h t r s (posVec v i)) =
    proj D m h t r s (posVec (innerVertex C v) i) :=
  innerForms_single D G C (pos v i)

/-- The first end of an edge of the induced graph is the first end of this edge in the whole
graph. -/
theorem inner_src (e : Fin (G.edgeSet C).card) :
    (innerVertex C ((G.induced C).src e)).val = G.src (G.innerEdge C e) := by simp [induced]

/-- The second end of an edge of the induced graph is the second end of this edge in the whole
graph. -/
theorem inner_tgt (e : Fin (G.edgeSet C).card) :
    (innerVertex C ((G.induced C).tgt e)).val = G.tgt (G.innerEdge C e) := by simp [induced]

/-- The difference of the positions along an edge in `C` and the time of this edge are the same for
the induced graph. -/
theorem subpoint_edge (e : Fin (G.edgeSet C).card) (q : X n m h t r s) :
    G.edgeMap (G.innerEdge C e) q = (G.induced C).edgeMap e (subpoint G C q) := by
  change (q.1 (G.src _) - q.1 (G.tgt _),q.2 _) =
    (q.1 (innerVertex C ((G.induced C).src e)) - q.1 (innerVertex C ((G.induced C).tgt e)),q.2 _)
  rw [inner_src,inner_tgt]

/-- **The propagator of an edge in `C`**, restricted to the defect, is the image of the propagator
of this edge in the induced graph. -/
theorem inner_prop (e : Fin (G.edgeSet C).card) (z : Fin (h+r) → ℂ)
    {q : X n m h t r s} (hp : 0 < q.2 (G.innerEdge C e)) :
    propagatorAlong (frame D m h t r s) (G.edgeMap (G.innerEdge C e)) z q =
      ExteriorAlgebra.map (innerForms D G C h t r s)
        (propagatorAlong (frame (innerMarks D C) _ h t r s) ((G.induced C).edgeMap e) z
          (subpoint G C q)) := by
  refine prop_map _ _ _ _ _ _ hp (subpoint_edge G C e q) ?_
  rw [vecs,vecs]
  simp only [vecsAlong,List.map_append,List.map_ofFn,Function.comp_def,Graph.symVec_yD,
    Graph.symVec_sD,subpoint,map_add,map_smul,map_sub,innerForms_time,innerForms_pos,
    inner_src,inner_tgt]

end HTProof.Graph.Defect
end
