module

public import HTProof.Universal.DefectCuts

/-!
# The propagator of an induced graph in the full restricted frame

Section 7, U8(d). Project away confined normal directions before or
after sending the inner generators to the full graph. The resulting
maps agree on every edge, including its time differential.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

def subpoint (q : X n m h t r s) : X C.card (G.edgeSet C).card h t r s :=
  (fun i => q.1 (innerVertex C i),fun j => q.2 (G.innerEdge C j))

theorem subpoint_on {q : X n m h t r s} (hq : On D q) :
    On (innerMarks D C) (subpoint G C q) :=
  fun _ hi => hq _ (Finset.mem_filter.mp hi).2

def innerVector (h t r s : ℕ) (j : J C.card (G.edgeSet C).card h t r s) :
    J n m h t r s → ℂ :=
  match ofLex j with
  | .inl a => posVec (innerVertex C (ofLex a).1) (ofLex a).2
  | .inr e => timeVec (G.innerEdge C e)

def innerForms (h t r s : ℕ) :
    (Dir (innerMarks D C) (G.edgeSet C).card h t r s → ℂ) →ₗ[ℂ] (Dir D m h t r s → ℂ) :=
  ∑ k : Dir (innerMarks D C) (G.edgeSet C).card h t r s,
    (LinearMap.proj k : (_ → ℂ) →ₗ[ℂ] ℂ).smulRight
      (proj D m h t r s (innerVector G C h t r s k.val))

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

theorem innerForms_time (e : Fin (G.edgeSet C).card) :
    innerForms D G C h t r s (proj (innerMarks D C) _ h t r s (timeVec e)) =
    proj D m h t r s (timeVec (G.innerEdge C e)) :=
  innerForms_single D G C (time e)

theorem innerForms_pos (v : Fin C.card) (i : Fin (h+r) ⊕ₗ Fin (t+s)) :
    innerForms D G C h t r s (proj (innerMarks D C) _ h t r s (posVec v i)) =
    proj D m h t r s (posVec (innerVertex C v) i) :=
  innerForms_single D G C (pos v i)

theorem inner_src (e : Fin (G.edgeSet C).card) :
    (innerVertex C ((G.induced C).src e)).val = G.src (G.innerEdge C e) := by simp [induced]

theorem inner_tgt (e : Fin (G.edgeSet C).card) :
    (innerVertex C ((G.induced C).tgt e)).val = G.tgt (G.innerEdge C e) := by simp [induced]

theorem subpoint_edge (e : Fin (G.edgeSet C).card) (q : X n m h t r s) :
    G.edgeMap (G.innerEdge C e) q = (G.induced C).edgeMap e (subpoint G C q) := by
  change (q.1 (G.src _) - q.1 (G.tgt _),q.2 _) =
    (q.1 (innerVertex C ((G.induced C).src e)) - q.1 (innerVertex C ((G.induced C).tgt e)),q.2 _)
  rw [inner_src,inner_tgt]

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
