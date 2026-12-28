module

public import HTProof.Universal.DefectSecondTrace

/-!
# The exterior test for two times

Section 7, U7. Carry the additional differential as part of the exterior
linear functional. It does not affect the Gaussian envelope.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {n m k h t r s : ℕ} (ω : Fin m) (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r))

def externalTest (a : Grassmann (PosDir n (h+r) (t+s))) (p : X n m h t r s) :
    Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s) →ₗ[ℂ] ℂ :=
  (edgeSign G C (h+r+(t+s)) * outsideShift G C u p) •
    (coeff Finset.univ ∘ₗ LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec ω))) ∘ₗ
      LinearMap.mulRight ℂ (outside D G C p) ∘ₗ
      LinearMap.mulLeft ℂ (involute (pullForm D m h t r s a)) ∘ₗ
      (ExteriorAlgebra.map (innerForms D G C h t r s)).toLinearMap)

theorem externalTest_eq {p q : X n m h t r s} (hx : p.1 = q.1)
    (ht : ∀ e ∉ G.edgeSet C, p.2 e = q.2 e) (hp : ∀ e ∉ G.edgeSet C, 0 < p.2 e)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    externalTest ω D G C u a p = externalTest ω D G C u a q := by
  rw [externalTest,externalTest,outside_eq D G C hx ht hp,outsideShift_eq G C u hx ht]

theorem trace_inside {p : X n m h t r s} (hp : ∀ e, 0 < p.2 e)
    (a : Grassmann (PosDir n (h+r) (t+s))) (i : Fin (G.edgeSet C).card) :
    G.lift.zFactor u p * Second.traceForm ω D G (G.innerEdge C i) p a =
      externalTest ω D G C u a p (pulse (innerMarks D C) (G.induced C) (G.innerWord C u).get
        i (subpoint G C p)) := by
  simp only [externalTest,pulse,Second.traceForm,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,map_smul,map_mul,
    ExteriorAlgebra.map_apply_ι,innerForms_time,smul_eq_mul]
  rw [shift_inside G C u p,product_inside D G C hp,mul_smul_comm,mul_smul_comm,mul_smul_comm,map_smul,
    smul_eq_mul,← mul_assoc (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec (G.innerEdge C i)))),
    ι_mul (proj D m h t r s (timeVec (G.innerEdge C i)))]
  simp only [mul_assoc]
  ring

theorem field_inside (a : TestForm n (h+r) (t+s)) (z : Points D h t r s m)
    (hp : ∀ e, 0 < z.2 e) (i : Fin (G.edgeSet C).card) :
    Second.field ω D G u a (time (G.innerEdge C i)) z =
      normalization D h r * externalTest ω D G C u (a (ambient D z).1) (ambient D z)
        (pulse (innerMarks D C) (G.induced C) (G.innerWord C u).get i (subpoint G C (ambient D z))) := by
  rw [Second.field_trace ω _ _ _ hp,trace_inside ω D G C u (p := ambient D z) hp]

section
variable {τ : Times m} (v : Fin n)

variable (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (a : TestForm n (h+r) (t+s))

def restLinear (I : Finset (PosDir n (h+r) (t+s))) :
    Grassmann (Dir D m h t r s) →ₗ[ℂ] ℂ :=
  coeff Finset.univ ∘ₗ LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec ω))) ∘ₗ
    LinearMap.mulLeft ℂ
    (involute (pullForm D m h t r s (monomial I)) *
      ExteriorAlgebra.map (innerForms D G C h t r s) y)

theorem expand_external (ht : ∀ e, 0 < τ e) (x : Positions n (h+r) (t+s)) :
    externalTest ω D G C u (a x) (x,τ) y =
      ∑ I, Form.coeff I a x * weights G τ (spectatorsList G C) x *
        (edgeSign G C (h+r+(t+s)) * outsideShift G C u (x,τ) *
          restLinear ω D G C y I (vectors D G h t r s τ (spectatorsList G C) x)) := by
  have he : a x = ∑ I, Form.coeff I a x • monomial I := (monomial.sum_repr (a x)).symm
  rw [he,externalTest,outside_vectors D G C ht]
  simp only [restLinear,LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,
    LinearMap.smul_apply,AlgHom.toLinearMap_apply,map_sum,map_smul,smul_eq_mul,Finset.sum_mul,
    smul_mul_assoc,mul_smul_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem external_bound (ha : IsTestData a) (ht : ∀ e, 0 < τ e) :
    ∃ (v : Fin n) (c : ℝ), 0 < c ∧
      ∀ y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s),
      Enveloped (fun x => Real.exp (-c * energy G C v x))
        (fun x => externalTest ω D G C u (a x) (x,τ) y) := by
  obtain ⟨v,K,hK,hv⟩ := ha.2.2
  obtain ⟨b,hb,hw⟩ := view_bound (H := h+r) (T := t+s) G C v ht
  refine ⟨v,b/2,half_pos hb,fun y => ?_⟩
  simp_rw [expand_external ω D G C u y a ht]
  refine Enveloped.sum _ _ fun I _ => ?_
  have hf : Enveloped (fun x => Real.exp (-Space.esq (x v))) (Form.coeff I a) := by
    simpa only [quad_pin,Pi.one_apply,div_one] using
      enveloped_of_support (ha.1 I) (ha.2.1 I) v hK
        (fun x hx => by simp [Form.coeff,hv x hx]) (τ := 1) zero_lt_one
  have he := weights_test (H := h+r) (T := t+s) G C v τ (show 0 < b/4 by positivity)
    ht (spectatorsList G C) (fun i hi => (mem_spectators G C i).mp hi)
  have hz := (((shift_slow (t := t) (s := s) G C u v ht).const_mul
      (edgeSign G C (h+r+(t+s)))).mul
      (vectors_slow D G C v ht (restLinear ω D G C y I))) (b/4) (by positivity)
  refine ((hf.mul he).mul hz).weaken (fun x => by positivity) (fun x => ?_)
  rw [← mul_assoc, mul_assoc (_ * ‖_‖)]
  refine (mul_le_mul_of_nonneg_right (hw x) (by positivity)).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

end

end HTProof.Graph.Defect.Rim
end
