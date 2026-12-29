module

public import HTProof.Universal.DefectFactors

/-!
# Bulk edges and defect edges

Layer U, for statements U0 and U3 of `SPEC.md` with a defect (section 7). Let `D` be the set of the
vertices of a graph on the defect, and let `E` be a set of edges between vertices on the defect. The
edges in `E` are the defect edges: they have the propagator of the defect. The other edges are bulk
edges: they have the propagator of the bulk, restricted to the configurations with the vertices `D`
on the defect (`edge`). Let the defect be smaller than the bulk.

* `direct_zero`: the propagator of a bulk edge between two vertices on the defect is zero.
* `selection`: so if the product of all propagators is not zero, `E` consists of all edges between
  vertices on the defect.
* `tangent_product`: if all edges are defect edges, the product is that of the same graph in the
  defect.
* `pure`: if all vertices are on the defect, the product is zero unless all edges are defect edges.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)

/-- The propagator of the edge `e` with the shift `z`, restricted to the configurations with the
vertices `D` on the defect: the propagator of the defect if `e` is in `E`, and that of the bulk
otherwise. For a defect edge only the components of the shift along the defect are used. -/
def edge (E : Finset (Fin m)) (h t r s : ℕ) (e : Fin m) (z : Fin (h+r) → ℂ) :
    Form (X n m h t r s) (Dir D m h t r s) :=
  if e ∈ E then
    propagatorAlong (frame D m h t r s) ((along h t r s).comp (G.edgeMap e)) (z ∘ Fin.castAdd r)
  else propagatorAlong (frame D m h t r s) (G.edgeMap e) z

/-- The product of the propagators of all edges, in their order, with the defect edges `E` and the
shifts `z`. -/
def product (E : Finset (Fin m)) (h t r s : ℕ) (z : Fin m → Fin (h+r) → ℂ) :
    Form (X n m h t r s) (Dir D m h t r s) :=
  (List.ofFn fun e => edge D G E h t r s e (z e)).prod

/-- Without defect edges `product` is the product of the propagators of the bulk, as in
`DefectForm.lean`. -/
theorem no_intrinsic (z : Fin m → Fin (h+r) → ℂ) :
    product D G ∅ h t r s z = Defect.product D G h t r s z := by
  simp [product,edge,Defect.product]

variable {q : X n m h t r s} (hq : On D q) (hp : ∀ e, 0 < q.2 e) (hc : 0 < r+s)
  (z : Fin m → Fin (h+r) → ℂ)

include hq hc in
/-- **A bulk edge between two vertices on the defect** has the propagator zero. -/
theorem direct_zero (e : Fin m) (ha : G.src e ∈ D) (hb : G.tgt e ∈ D) (ht : 0 < q.2 e) :
    propagatorAlong (frame D m h t r s) (G.edgeMap e) (z e) q = 0 := by
  have hz : 0 ∈ vecsAlong (frame D m h t r s) (G.edgeMap e) q := by
    rw [vecs,List.mem_map]
    rcases Nat.eq_zero_or_pos r with hr|hr
    · let b : Fin s := ⟨0,by omega⟩
      refine ⟨_,List.mem_append_right _ (List.mem_ofFn.mpr ⟨Fin.natAdd t b,rfl⟩),?_⟩
      erw [G.symVec_sD,(hq _ ha).2,(hq _ hb).2,sub_zero,Complex.ofReal_zero,zero_smul,
        zero_add,map_smul,map_sub,proj_normal D ha (.inr b),proj_normal D hb (.inr b),
        sub_zero,smul_zero]
    · let a : Fin r := ⟨0,hr⟩
      refine ⟨_,List.mem_append_left _ (List.mem_ofFn.mpr ⟨Fin.natAdd h a,rfl⟩),?_⟩
      erw [G.symVec_yD,(hq _ ha).1,(hq _ hb).1,sub_zero,map_zero,zero_smul,
        zero_add,map_smul,map_sub,proj_normal D ha (.inl a),proj_normal D hb (.inl a),
        sub_zero,smul_zero]
  rw [propagatorAlong_apply _ _ _ (p := q) ht,List.prod_eq_zero (List.mem_map.mpr
    ⟨0,hz,map_zero _⟩),smul_zero]

include hq hp hc in
/-- If the product of the propagators is not zero, the defect edges are all edges between vertices
on the defect. -/
theorem selection {E : Finset (Fin m)} (had : E ⊆ G.edgeSet D)
    (hn : product D G E h t r s z q ≠ 0) : E = G.edgeSet D := by
  refine Finset.Subset.antisymm had fun e he => ?_
  by_contra ho
  have hh : G.src e ∈ D ∧ G.tgt e ∈ D := by simpa [Graph.edgeSet,Graph.mem_edgeList] using he
  apply hn
  rw [product,Pi.list_prod_apply]
  refine List.prod_eq_zero (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨e,rfl⟩,?_⟩)
  exact (congrFun (ite_eq_right ho : edge D G E h t r s e (z e) = _) q).trans
    (direct_zero D G hq hc z e hh.1 hh.2 (hp e))

include hp in
/-- If all edges are defect edges, the product of the propagators is the one of the graph in the
defect, at the tangential positions. -/
theorem tangent_product :
    product D G Finset.univ h t r s z q =
      ExteriorAlgebra.map (tangentForms D m h t r s)
        ((List.ofFn fun e => propagatorAlong (graphFrame n m h t) (G.edgeMap e)
          (z e ∘ Fin.castAdd r)).prod (tangentPoint q)) := by
  simp only [product,edge,Finset.mem_univ,↓reduceIte,Pi.list_prod_apply,List.map_ofFn,
    map_list_prod,Function.comp_def,tangent_edge D G _ _ (hp _)]

include hq hp hc in
/-- If all vertices are on the defect, the product of the propagators is zero unless all edges are
defect edges. -/
theorem pure {E : Finset (Fin m)} (hd : D = Finset.univ) :
    product D G E h t r s z q =
      if E = Finset.univ then product D G Finset.univ h t r s z q else 0 := by
  have he : G.edgeSet D = Finset.univ := by ext; simp [Graph.edgeSet,Graph.mem_edgeList,hd]
  split
  · grind
  · rename_i hn
    exact by_contra fun h => hn ((selection D G hq hp hc z (by simp [he]) h).trans he)

end HTProof.Graph.Defect.Intrinsic
end
