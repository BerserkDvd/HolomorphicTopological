module

public import HTProof.Universal.IntrinsicShuffle
public import HTProof.Universal.DefectView

/-!
# A linear test of the marked current on the induced mixed graph

Section 7, U8(d). The internal word uses the same splitLetter as bulk
insertion. The test functional contains every outer propagator and
every outer derivative, and can be evaluated at arbitrary positive
values of the inner clocks. It is independent of the marked edge.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r))

/-- Extend the external test off the defect using the full Gaussian.
The correction to the heat normalization is constant at fixed time. -/
def outside (q : X n m h t r s) : Grassmann (Dir D m h t r s) :=
  ((spectatorsList G C).map fun e => (adjust E t s e * weightAt 0 (G.edgeMap e q)) •
    ((vectors D G E q e).map (ExteriorAlgebra.ι ℂ)).prod).prod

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

theorem outside_eq {p q : X n m h t r s} (hx : p.1 = q.1)
    (ht : ∀ e ∉ G.edgeSet C, p.2 e = q.2 e) :
    outside D G E C p = outside D G E C q := by
  refine congrArg List.prod (List.map_congr_left fun e he => ?_)
  have h := same_edge G hx (ht e ((mem_spectators G C e).mp he))
  simp only [vectors,vecsAlong,ContinuousLinearMap.comp_apply,h]

def pulse (e : Fin m) (q : X n m h t r s) : Grassmann (Dir D m h t r s) :=
  G.lift.zFactor u q • (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e)) *
    product D G E h t r s 0 q)

def externalTest (a : Grassmann (PosDir n (h+r) (t+s))) (p : X n m h t r s) :
    Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s) →ₗ[ℂ] ℂ :=
  (edgeSign G E C h t r s * outsideShift G C u p) •
    (coeff Finset.univ ∘ₗ LinearMap.mulRight ℂ (outside D G E C p) ∘ₗ
      LinearMap.mulLeft ℂ (involute (pullForm D m h t r s a)) ∘ₗ
      (ExteriorAlgebra.map (innerForms D G C h t r s)).toLinearMap)

theorem externalTest_eq {p q : X n m h t r s} (hx : p.1 = q.1)
    (ht : ∀ e ∉ G.edgeSet C, p.2 e = q.2 e)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    externalTest D G E C u a p = externalTest D G E C u a q := by
  rw [externalTest,externalTest,outside_eq D G E C hx ht,outsideShift_eq G C u hx ht]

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

theorem field_inside (he : E ⊆ G.edgeSet D) (a : TestForm n (h+r) (t+s)) (z : Points D h t r s m)
    (hp : ∀ e, 0 < z.2 e) (i : Fin (G.edgeSet C).card) :
    field D G E u a (GraphDir.time (G.innerEdge C i)) z =
      normalization D h r * externalTest D G E C u (a (ambient D z).1) (ambient D z)
        (pulse (innerMarks D C) (G.induced C) (innerSpecies G E C) (G.innerWord C u).get i (subpoint G C (ambient D z))) := by
  rw [field_trace he _ _ _ hp,trace_inside D G E C u (p := ambient D z) he (on_ambient D z) hp]

end HTProof.Graph.Defect.Intrinsic
end
