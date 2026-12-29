module

public import HTProof.Universal.DefectSeparate
public import HTProof.Universal.DefectView
public import HTProof.Universal.IntrinsicFacePull
public import HTProof.Universal.IntrinsicShuffle

/-!
# Separating a subgraph from the other edges

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

Let `C` be a set of vertices of a graph with bulk and defect edges.

* `outside`: the product of the propagators of the edges outside `C`, with the Gaussians in all
  directions of the bulk. It does not depend on the Schwinger times of the edges in `C`.
* `product_inside`: if the vertices in `D` are on the defect, the product of all propagators is the
  sign `edgeSign` times the product for the induced graph times `outside`.
* `pulse`: the form on the face of the edge `e`, `dt_e` times the product of the propagators and of
  the factors of the derivatives in the shifts.
* `externalTest`: a linear functional on the forms of the induced graph. It is the coefficient of
  all differentials in the product with the test form, the propagators of the edges outside `C` and
  the factors of their derivatives in the shifts.
* `field_inside`: the density on the face of an edge `e` in `C`, that is, the coefficient of all
  differentials in `dt_e` times the form of the graph, is the value of `externalTest` on the form
  `pulse` of the induced graph, up to a power of `π`. The functional is the same for all edges in
  `C` and for all their times.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r))

/-- The product of the propagators of the edges outside `C`, in their order, as a function of all
positions and times. Off the defect a defect edge has the Gaussian in all directions of the bulk,
with the constant `adjust`. -/
def outside (q : X n m h t r s) : Grassmann (Dir D m h t r s) :=
  ((spectatorsList G C).map fun e => (adjust E t s e * weightAt 0 (G.edgeMap e q)) •
    ((vectors D G E q e).map (ExteriorAlgebra.ι ℂ)).prod).prod

/-- If the vertices in `D` are on the defect, the propagator of an edge is its Gaussian in all
directions of the bulk, with the constant `adjust`, times its one-forms. -/
theorem extended_edge {p : X n m h t r s} (he : E ⊆ G.edgeSet D) (ho : On D p)
    (e : Fin m) (hp : 0 < p.2 e) :
    edge D G E h t r s e 0 p = (adjust E t s e * weightAt 0 (G.edgeMap e p)) •
      ((vectors D G E p e).map (ExteriorAlgebra.ι ℂ)).prod := by
  by_cases hi : e ∈ E
  · rw [edge,ite_eq_left hi,vectors,ite_eq_left hi,propagatorAlong_apply _ _ _ hp,
      adjusted D G E he ho e hi]
    rfl
  · rw [edge,ite_eq_right hi,vectors,ite_eq_right hi,propagatorAlong_apply _ _ _ hp,
      adjust,ite_eq_right hi,one_mul]

/-- **The product of the propagators, separated.** If the vertices in `D` are on the defect, it is
the sign `edgeSign` times the product for the graph induced on `C`, embedded into the forms of the
whole graph, times the product of the propagators of the other edges. -/
theorem product_inside {p : X n m h t r s} (he : E ⊆ G.edgeSet D) (ho : On D p)
    (hp : ∀ i, 0 < p.2 i) :
    product D G E h t r s 0 p = edgeSign G E C h t r s •
      (ExteriorAlgebra.map (innerForms D G C h t r s)
        (product (innerMarks D C) (G.induced C) (innerSpecies G E C)
          h t r s 0 (subpoint G C p)) * outside D G E C p) := by
  let w := fun i => edge D G E h t r s i 0 p
  have hOut : ((spectatorsList G C).map w).prod = outside D G E C p :=
    congrArg List.prod (List.map_congr_left fun i _ => extended_edge D G E he ho i (hp i))
  rw [product,Pi.list_prod_apply,List.map_ofFn,List.ofFn_eq_map]
  change ((List.finRange m).map w).prod = _
  rw [shuffle (G.edgeSet C) _ w (edge_swap D G E hp),sorted_filter,← hOut]
  refine congrArg (fun z => edgeSign G E C h t r s • (z * _)) ?_
  rw [product,Pi.list_prod_apply,List.map_ofFn,List.ofFn_eq_map,map_list_prod,List.map_map,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => inner_edge D G E C i (hp _))

/-- The form `outside` depends only on the positions and on the times of the edges outside `C`. -/
theorem outside_eq {p q : X n m h t r s} (hx : p.1 = q.1)
    (ht : ∀ e ∉ G.edgeSet C, p.2 e = q.2 e) :
    outside D G E C p = outside D G E C q := by
  refine congrArg List.prod (List.map_congr_left fun e he => ?_)
  have h := same_edge G hx (ht e ((mem_spectators G C e).mp he))
  simp only [vectors,vecsAlong,ContinuousLinearMap.comp_apply,h]

/-- The form on the face of the edge `e`: `dt_e` times the product of the propagators at zero
shifts, times the factors of the derivatives in the shifts. -/
def pulse (e : Fin m) (q : X n m h t r s) : Grassmann (Dir D m h t r s) :=
  G.lift.zFactor u q • (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) *
    product D G E h t r s 0 q)

/-- The linear functional on the forms of the induced graph which is given by the test form `a` and
the edges outside `C`: the coefficient of all differentials in the product with `a` and with the
propagators of these edges, times the factors of their derivatives in the shifts and the sign
`edgeSign`. -/
def externalTest (a : Grassmann (PosDir n (h+r) (t+s))) (p : X n m h t r s) :
    Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s) →ₗ[ℂ] ℂ :=
  (edgeSign G E C h t r s * outsideShift G C u p) •
    (coeff Finset.univ ∘ₗ LinearMap.mulRight ℂ (outside D G E C p) ∘ₗ
      LinearMap.mulLeft ℂ (involute (pullForm D m h t r s a)) ∘ₗ
      (ExteriorAlgebra.map (innerForms D G C h t r s)).toLinearMap)

/-- The functional `externalTest` depends only on the positions and on the times of the edges
outside `C`. -/
theorem externalTest_eq {p q : X n m h t r s} (hx : p.1 = q.1)
    (ht : ∀ e ∉ G.edgeSet C, p.2 e = q.2 e)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    externalTest D G E C u a p = externalTest D G E C u a q := by
  rw [externalTest,externalTest,outside_eq D G E C hx ht,outsideShift_eq G C u hx ht]

/-- The coefficient of all differentials in `dt_e` times the test form times the propagators, for an
edge `e` in `C`, is the value of `externalTest` on the form `pulse` of the induced graph. -/
theorem trace_inside {p : X n m h t r s} (he : E ⊆ G.edgeSet D) (ho : On D p)
    (hp : ∀ e, 0 < p.2 e)
    (a : Grassmann (PosDir n (h+r) (t+s))) (i : Fin (G.edgeSet C).card) :
    G.lift.zFactor u p * traceForm D G E (G.innerEdge C i) p a =
      externalTest D G E C u a p (pulse (innerMarks D C) (G.induced C) (innerSpecies G E C) (G.innerWord C u).get
        i (subpoint G C p)) := by
  simp only [externalTest,pulse,traceForm,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,map_smul,map_mul,
    ExteriorAlgebra.map_apply_ι,innerForms_time,smul_eq_mul]
  rw [shift_inside G C u p,product_inside D G E C he ho hp,mul_smul_comm,mul_smul_comm,map_smul,
    smul_eq_mul,← mul_assoc (ExteriorAlgebra.ι ℂ _),ι_mul]
  simp only [mul_assoc]
  ring

/-- **The density on the face of an edge in `C`** is the value of `externalTest` on the form `pulse`
of the induced graph, up to the powers of `π` in the volume of the positions. -/
theorem field_inside (he : E ⊆ G.edgeSet D) (a : TestForm n (h+r) (t+s)) (z : Points D h t r s m)
    (hp : ∀ e, 0 < z.2 e) (i : Fin (G.edgeSet C).card) :
    field D G E u a (GraphDir.time (G.innerEdge C i)) z =
      normalization D h r * externalTest D G E C u (a (ambient D z).1) (ambient D z)
        (pulse (innerMarks D C) (G.induced C) (innerSpecies G E C) (G.innerWord C u).get i (subpoint G C (ambient D z))) := by
  rw [field_trace he _ _ _ hp,trace_inside D G E C u (p := ambient D z) he (on_ambient D z) hp]

end HTProof.Graph.Defect.Intrinsic
end
