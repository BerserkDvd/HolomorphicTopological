module

public import HTProof.Universal.DefectCutKernel
public import HTProof.Universal.IntrinsicContract

/-!
# The one-forms of the extended propagator of an edge

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The propagator of an edge,
extended to all positions in the bulk (`piece`), is a Gaussian factor times the product of a list of
one-forms (`slots`). For a bulk edge these are the forms `dy^a` and `ds^b` for all directions of the
bulk, and for a defect edge only those for the directions along the defect. A linear map of the
differentials acts on each of these one-forms.

* `piece_slots`: this formula for the propagator.
* `cut_slots`: the one-forms of an edge outside `G[C]`, if the differentials of the positions of the
  vertices in `C` are identified.
* `diagonal_slots`: if the positions of these vertices are equal too, they are the one-forms of the
  edge in the contracted graph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir
variable {n m h t r s : ℕ} (G : Graph n m) (E : Finset (Fin m))

/-- The one-forms of the propagator of the edge `e`, in their order: for a defect edge only those
for the directions along the defect. -/
def slots (p : X n m h t r s) (e : Fin m) :=
  let F := graphFrame n m (h+r) (t+s)
  if e ∈ E then vecsAlong F ((along h t r s).comp (G.edgeMap e)) p
  else vecsAlong F (G.edgeMap e) p

/-- The extended propagator of an edge is its Gaussian factor times the product of its one-forms. -/
theorem piece_slots (p : X n m h t r s) (e : Fin m) (hp : 0 < p.2 e) :
    piece G E h t r s e p = (adjust E t s e * weightAt 0 (G.edgeMap e p)) •
      ((slots G E p e).map (ExteriorAlgebra.ι ℂ)).prod := by
  rw [piece,Pi.mul_apply,Form.ofFun,← Algebra.smul_def,Pi.list_prod_apply]
  unfold block slots
  by_cases he : e ∈ E
  · simp only [he,↓reduceIte]
    rw [formsAlong_apply _ _ (p := p) hp]
  · simp only [he,↓reduceIte]
    rw [formsAlong_apply _ _ (p := p) hp]

/-- The image of the one-forms of an edge under a linear map of the differentials. -/
theorem slots_map {I : Type} (p : X n m h t r s) (e : Fin m)
    (L : (J n m h t r s → ℂ) →ₗ[ℂ] (I → ℂ)) :
    (slots G E p e).map L =
      let F := graphFrame n m (h+r) (t+s)
      let Y := fun a => L (F.symVec ((yD a (G.edgeMap e p)).comp (G.edgeMap e)))
      let S := fun b => L (F.symVec ((sD b (G.edgeMap e p)).comp (G.edgeMap e)))
      if e ∈ E then List.ofFn (Y ∘ Fin.castAdd r) ++ List.ofFn (S ∘ Fin.castAdd s)
      else List.ofFn Y ++ List.ofFn S := by
  unfold slots
  split <;> simp only [vecsAlong,List.map_append,List.map_ofFn] <;> rfl

variable (D : Finset (Fin n)) (C : Finset (Fin n))

/-- The one-forms of an edge outside `G[C]`, restricted to the configurations with the vertices `D`
on the defect, after the identification of the differentials of the positions of the vertices in
`C`. They are the images of the one-forms of this edge in the graph `exteriorEdges C`. -/
theorem cut_slots (p : X n m h t r s) (e : Fin (G.edgeSet C)ᶜ.card) :
    (vectors D G E p (G.outerEdge C e)).map (cutLinear D G C h t r s) =
      (slots (G.exteriorEdges C) (outerSpecies G E C) (p.1,edgeTimes G C p.2) e).map
        (diagFrame D C _ h t r s) := by
  have hv : vectors D G E p (G.outerEdge C e) =
      (slots G E p (G.outerEdge C e)).map (proj D m h t r s) := by
    unfold vectors slots
    split <;> simp only [vecsAlong,List.map_append,List.map_ofFn] <;> rfl
  rw [hv,List.map_map,← LinearMap.coe_comp,slots_map,slots_map]
  simp only [Function.comp_def,LinearMap.comp_apply,symVec_yD,symVec_sD,map_add,map_sub,
    map_smul,cut_position,cut_outer,diagFrame,embed_time,embed_pos,outerSpecies,
    Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

/-- At equal positions of the vertices in `C`, and after the identification of their differentials,
the one-forms of an edge outside `G[C]` are those of the edge in the contracted graph. -/
theorem diagonal_slots (x : Positions (Cᶜ.card+1) (h+r) (t+s))
    (ν : Times (G.edgeSet C)ᶜ.card) (e : Fin (G.edgeSet C)ᶜ.card) :
    (slots (G.exteriorEdges C) (outerSpecies G E C) (x ∘ collapse C,ν) e).map
        (diagFrame D C _ h t r s) =
      (slots (G.contract C) (outerSpecies G E C) (x,ν) e).map
        (proj (outerMarks D C) _ h t r s) := by
  rw [slots_map,slots_map]
  simp only [Function.comp_def,symVec_yD,symVec_sD,map_add,map_sub,
    map_smul,diagFrame,embed_time,embed_pos]
  rfl

end HTProof.Graph.Defect.Intrinsic
end
