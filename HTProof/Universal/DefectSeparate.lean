module

public import HTProof.Universal.DefectShuffle
public import HTProof.Universal.GraphInsertionPoly

/-!
# A linear test of the marked current on the induced graph

Section 7, U8(d). The internal word uses the same splitLetter as bulk
insertion. The test functional contains every outer propagator and
every outer derivative, and can be evaluated at arbitrary positive
values of the inner clocks. It is independent of the marked edge.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r))

def outsideShift (p : X n m h t r s) : ℂ :=
  ((G.outerWord C u).map fun i => -yCoord i.2 (G.edgeMap (G.outerEdge C i.1) p)).prod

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

theorem outsideShift_eq {p q : X n m h t r s} (hx : p.1 = q.1)
    (ht : ∀ e ∉ G.edgeSet C, p.2 e = q.2 e) :
    outsideShift G C u p = outsideShift G C u q := by
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  rw [same_edge G hx (ht _ (Finset.mem_compl.mp (G.outerEdge C i.1).prop))]

def pulse (e : Fin m) (q : X n m h t r s) : Grassmann (Dir D m h t r s) :=
  G.lift.zFactor u q • (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) *
    product D G h t r s 0 q)

def externalTest (a : Grassmann (PosDir n (h+r) (t+s))) (p : X n m h t r s) :
    Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s) →ₗ[ℂ] ℂ :=
  (edgeSign G C (h+r+(t+s)) * outsideShift G C u p) •
    (coeff Finset.univ ∘ₗ LinearMap.mulRight ℂ (outside D G C p) ∘ₗ
      LinearMap.mulLeft ℂ (involute (pullForm D m h t r s a)) ∘ₗ
      (ExteriorAlgebra.map (innerForms D G C h t r s)).toLinearMap)

theorem externalTest_eq {p q : X n m h t r s} (hx : p.1 = q.1)
    (ht : ∀ e ∉ G.edgeSet C, p.2 e = q.2 e) (hp : ∀ e ∉ G.edgeSet C, 0 < p.2 e)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    externalTest D G C u a p = externalTest D G C u a q := by
  rw [externalTest,externalTest,outside_eq D G C hx ht hp,outsideShift_eq G C u hx ht]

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

theorem field_inside (a : TestForm n (h+r) (t+s)) (z : Points D h t r s m)
    (hp : ∀ e, 0 < z.2 e) (i : Fin (G.edgeSet C).card) :
    field D G u a (time (G.innerEdge C i)) z =
      normalization D h r * externalTest D G C u (a (ambient D z).1) (ambient D z)
        (pulse (innerMarks D C) (G.induced C) (G.innerWord C u).get i (subpoint G C (ambient D z))) := by
  rw [field_trace _ _ _ hp,trace_inside D G C u (p := ambient D z) hp]

end HTProof.Graph.Defect
end
