module

public import HTProof.Universal.IntrinsicNormal

/-!
# The form of a graph as a product of a tangential and a normal factor

Layer U, for statements U0, U6 and U8 of `SPEC.md` with a defect (section 7). The propagator of a
bulk edge is the product of a factor along the defect and a normal factor, at the same time. The
propagator of a defect edge has only a factor along the defect. Let the defect edges be all edges
between vertices on the defect. Then the ordered product of the propagators is, up to a sign, the
product of two forms (`factors`):

* the form of the graph in the defect, with all vertices and all edges, at the tangential positions,
  and
* the form of the graph in the normal directions, in which the vertices on the defect are contracted
  to one vertex at position zero and only the bulk edges remain.

The sign `phase` contains `(-1)^(r t)` for each bulk edge, and `(-1)^((r+s) (h+t))` for each pair of
a bulk edge and a later edge.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [LinearOrder I]

/-- The sign of splitting the propagators of the edges in a list and moving the normal factors to
the back: `(-1)^(r t)` for each bulk edge and `(-1)^((r+s) (h+t))` for each pair of a bulk edge and
a later edge. -/
def phase (h t r s : ℕ) : List (Fin m) → ℂ
  | [] => 1
  | e :: l => if e ∈ G.edgeSet D then phase h t r s l
    else (-1 : ℂ)^(r*t) * (phase h t r s l * (-1)^((r+s)*(l.length*(h+t))))

/-- The ordered product of the propagators of the edges in `l` is the product of their factors along
the defect times the product of the normal factors of the bulk edges, with the sign `phase`. -/
theorem split (z : Fin m → Fin (h+r) → ℂ) (l : List (Fin m))
    {q : X n m h t r s} (hp : ∀ e, 0 < q.2 e) :
    (l.map fun e => edge D G (G.edgeSet D) h t r s e (z e)).prod q =
      phase D G h t r s l •
        ((l.map fun e => propagatorAlong (frame D m h t r s)
          ((along h t r s).comp (G.edgeMap e)) (z e ∘ Fin.castAdd r)).prod q *
        ((l.filter fun e => e ∉ G.edgeSet D).map fun e => propagatorAlong (frame D m h t r s)
          ((across h t r s).comp (G.edgeMap e)) (z e ∘ Fin.natAdd h)).prod q) := by
  induction l with
  | nil => simp [phase]
  | cons e l ih =>
    rw [List.map_cons,List.prod_cons,Pi.mul_apply,ih,edge,phase,List.filter_cons]
    by_cases he : e ∈ G.edgeSet D
    · simp only [he,↓reduceIte,not_true_eq_false,decide_false,Bool.false_eq_true,
        List.map_cons,List.prod_cons,Pi.mul_apply,mul_smul_comm,mul_assoc]
    · have hm := propagator_mul_prod (frame D m h t r s) ((across h t r s).comp (G.edgeMap e))
        (z e ∘ Fin.natAdd h) (fun i => (along h t r s).comp (G.edgeMap i))
        (fun i => z i ∘ Fin.castAdd r) l (p := q) (hp e) (fun i => hp i)
      simp only [he,↓reduceIte,not_false_eq_true,decide_true,List.map_cons,List.prod_cons,Pi.mul_apply]
      rw [split_edge _ (G.edgeMap e) (z e) (p := q) (hp e),smul_mul_smul_comm,mul_assoc,
        ← mul_assoc (propagatorAlong _ ((across h t r s).comp (G.edgeMap e)) _ _),
        hm,smul_mul_assoc,mul_smul_comm,smul_smul]
      simp only [mul_assoc]

/-- The bulk edges in their order are the edges of the graph in which the vertices on the defect are
contracted. -/
theorem filter_bulk :
    ((List.finRange m).filter fun e => e ∉ G.edgeSet D) =
      (List.finRange _).map (clocks D G) := by
  refine ((List.sortedLT_finRange m).pairwise.filter _).sortedLT.eq_of_mem_iff
    ((List.sortedLT_finRange _).pairwise.map (clocks D G)
      fun _ _ h => (G.outerEdge D).strictMono h).sortedLT fun e => ?_
  simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_map]
  constructor
  · intro he
    obtain ⟨i,hi⟩ := (G.outerEdge D).surjective ⟨e,Finset.mem_compl.mpr he⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact Finset.mem_compl.mp (G.outerEdge D i).prop

/-- **The product of the propagators** is the form of the graph in the defect times the form of the
contracted graph in the normal directions, with the sign `phase`. -/
theorem factors (z : Fin m → Fin (h+r) → ℂ)
    {q : X n m h t r s} (hq : On D q) (hp : ∀ e, 0 < q.2 e) :
    product D G (G.edgeSet D) h t r s z q = phase D G h t r s (List.finRange m) •
      (Grassmann.ext (leftDir D m h t r s)
        ((List.ofFn fun e => propagatorAlong (graphFrame n m h t)
          (G.edgeMap e) (z e ∘ Fin.castAdd r)).prod (tangentPoint q)) *
       Grassmann.ext (normalDir D (clocks D G) h t r s)
        ((List.ofFn fun i => propagatorAlong (graphFrame Dᶜ.card _ r s)
          ((G.contract D).anchoredEdgeMap i) (z (clocks D G i) ∘ Fin.natAdd h)).prod
            (restricted D G q))) := by
  rw [product,List.ofFn_eq_map,split D G z _ hp,filter_bulk]
  simp only [List.ofFn_eq_map,Pi.list_prod_apply,map_list_prod,List.map_map,Function.comp_def]
  congr 2
  · refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
    rw [tangent_edge D G _ _ (hp e),left_eq]
    rfl
  · exact congrArg List.prod (List.map_congr_left fun i _ => normal_edge D G i _ hq (hp _))

end HTProof.Graph.Defect.Intrinsic
end
