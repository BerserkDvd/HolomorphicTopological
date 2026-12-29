module

public import HTProof.Universal.DefectFacePull
public import HTProof.Universal.DefectShuffle
public import HTProof.Universal.GraphInsertionPoly

/-!
# The integrand as a functional on the forms of an induced graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph. An edge is in `C` if both its ends are, and outside `C` otherwise. Insert the differential
of the Schwinger time of an edge in `C` into the integrand. The integrand is then the value of a
linear functional `externalTest` at the form `pulse` of the graph induced on `C` (`trace_inside`,
`field_inside`). The form `pulse` contains this differential and the propagators and derivatives of
the edges in `C`. The functional contains the test form and the propagators and derivatives of the
edges outside `C`. It is the same for all edges in `C`, and it does not depend on their times
(`externalTest_eq`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r))

/-- The factors of those derivatives in the word `u` which belong to edges outside `C`. -/
def outsideShift (p : X n m h t r s) : ℂ :=
  ((G.outerWord C u).map fun i => -yCoord i.2 (G.edgeMap (G.outerEdge C i.1) p)).prod

/-- The factors of all derivatives are those of the induced graph times those of the edges outside
`C`. -/
theorem shift_inside (p : X n m h t r s) :
    G.lift.zFactor u p =
      (G.induced C).lift.zFactor (G.innerWord C u).get (subpoint G C p) * outsideShift G C u p := by
  let w := fun i : Fin m × Fin (h+r) => -yCoord i.2 (G.edgeMap i.1 p)
  have hh := G.splitWord_prod C u w
  simp only [w,subpoint_edge] at hh
  simp only [zFactor,lift_anchoredEdgeMap,outsideShift]
  rw [← hh]
  congr 1
  let f := fun i : Fin (G.edgeSet C).card × Fin (h+r) =>
    -yCoord i.2 ((G.induced C).edgeMap i.1 (subpoint G C p))
  change ((G.innerWord C u).map f).prod = ∏ i, f ((G.innerWord C u).get i)
  rw [← List.prod_ofFn,← Function.comp_def,← List.map_ofFn,List.ofFn_get]

/-- The factors for the edges outside `C` do not depend on the times of the edges in `C`. -/
theorem outsideShift_eq {p q : X n m h t r s} (hx : p.1 = q.1)
    (ht : ∀ e ∉ G.edgeSet C, p.2 e = q.2 e) :
    outsideShift G C u p = outsideShift G C u q := by
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  rw [same_edge G hx (ht _ (Finset.mem_compl.mp (G.outerEdge C i.1).prop))]

/-- The form of a graph with the differential of the time of the edge `e` inserted: the factors of
the derivatives `u` times `dt_e` times the product of the restricted propagators, without shifts. -/
def pulse (e : Fin m) (q : X n m h t r s) : Grassmann (Dir D m h t r s) :=
  G.lift.zFactor u q • (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) *
    product D G h t r s 0 q)

/-- The linear functional on the forms of the graph induced on `C` which contains the rest of the
integrand at the configuration `p`: the constant test form `a` and the propagators and derivatives
of the edges outside `C`. Its value is the top coefficient. The sign is that of moving the
propagators of the edges in `C` to the front. -/
def externalTest (a : Grassmann (PosDir n (h+r) (t+s))) (p : X n m h t r s) :
    Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s) →ₗ[ℂ] ℂ :=
  (edgeSign G C (h+r+(t+s)) * outsideShift G C u p) •
    (coeff Finset.univ ∘ₗ LinearMap.mulRight ℂ (outside D G C p) ∘ₗ
      LinearMap.mulLeft ℂ (involute (pullForm D m h t r s a)) ∘ₗ
      (ExteriorAlgebra.map (innerForms D G C h t r s)).toLinearMap)

/-- The functional `externalTest` does not depend on the times of the edges in `C`. -/
theorem externalTest_eq {p q : X n m h t r s} (hx : p.1 = q.1)
    (ht : ∀ e ∉ G.edgeSet C, p.2 e = q.2 e) (hp : ∀ e ∉ G.edgeSet C, 0 < p.2 e)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    externalTest D G C u a p = externalTest D G C u a q := by
  rw [externalTest,externalTest,outside_eq D G C hx ht hp,outsideShift_eq G C u hx ht]

/-- The integrand with the differential of the time of an edge in `C`, for a constant test form, is
the value of the functional `externalTest` at the form `pulse` of the induced graph. -/
theorem trace_inside {p : X n m h t r s} (hp : ∀ e, 0 < p.2 e)
    (a : Grassmann (PosDir n (h+r) (t+s))) (i : Fin (G.edgeSet C).card) :
    G.lift.zFactor u p * traceForm D G (G.innerEdge C i) p a =
      externalTest D G C u a p (pulse (innerMarks D C) (G.induced C) (G.innerWord C u).get
        i (subpoint G C p)) := by
  simp only [externalTest,pulse,traceForm,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,map_smul,map_mul,
    ExteriorAlgebra.map_apply_ι,innerForms_time,smul_eq_mul]
  rw [shift_inside G C u p,product_inside D G C hp,mul_smul_comm,mul_smul_comm,map_smul,
    smul_eq_mul,← mul_assoc (ExteriorAlgebra.ι ℂ _),ι_mul]
  simp only [mul_assoc]
  ring

/-- The component `field` of the current of the graph in the direction of the time of an edge in `C`
is the value of `externalTest` at the form `pulse` of the induced graph, times the power of `π` in
the volume of the positions. -/
theorem field_inside (a : TestForm n (h+r) (t+s)) (z : Points D h t r s m)
    (hp : ∀ e, 0 < z.2 e) (i : Fin (G.edgeSet C).card) :
    field D G u a (time (G.innerEdge C i)) z =
      normalization D h r * externalTest D G C u (a (ambient D z).1) (ambient D z)
        (pulse (innerMarks D C) (G.induced C) (G.innerWord C u).get i (subpoint G C (ambient D z))) := by
  rw [field_trace _ _ _ hp,trace_inside D G C u (p := ambient D z) hp]

end HTProof.Graph.Defect
end
