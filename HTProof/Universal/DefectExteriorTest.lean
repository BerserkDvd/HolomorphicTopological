module

public import HTProof.Universal.DefectView

/-!
# Smooth Gaussian decay of the exterior test

Section 7, U8(d). At fixed positive exterior clocks the kernel acting
on the inner pulse is smooth, with all derivatives bounded by one
Gaussian in the observed position and the exterior differences.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r)) {τ : Times m} (v : Fin n)

def vectors (h t r s : ℕ) (τ : Times m) (l : List (Fin m)) (x : Positions n (h+r) (t+s)) :=
  (l.map fun e =>
    ((vecsAlong (frame D m h t r s) (G.edgeMap e) (x,τ)).map (ExteriorAlgebra.ι ℂ)).prod).prod

theorem outside_vectors (ht : ∀ e, 0 < τ e) (x : Positions n (h+r) (t+s)) :
    outside D G C (h := h) (t := t) (r := r) (s := s) (x,τ) =
      weights G τ (spectatorsList G C) x • vectors D G h t r s τ (spectatorsList G C) x := by
  rw [outside,← show spectatorsList G C = (List.finRange m).filter (fun i => i ∉ G.edgeSet C) from rfl,weights,vectors]
  induction spectatorsList G C with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    rw [propagatorAlong_apply _ (G.edgeMap i) _ (p := (x,τ)) (ht i),smul_mul_assoc,mul_smul_comm,smul_smul]
    rfl

theorem vectors_slow (ht : ∀ e, 0 < τ e) :
    SlowForm (energy G C v) (vectors D G h t r s τ (spectatorsList G C)) := by
  unfold vectors
  refine SlowForm.list_prod (fun x => sq_nonneg _) _ _ fun e he => ?_
  exact (edge_energy G C v ((mem_spectators G C e).mp he) (ht e)).vectors
    (frame D m h t r s) (G.edgeMap e) (fun x => (x,τ)) (fun _ => rfl)

theorem shift_slow (ht : ∀ e, 0 < τ e) :
    Slow (energy G C v) (fun x : Positions n (h+r) (t+s) => outsideShift G C u (x,τ)) := by
  unfold outsideShift
  refine Slow.list_prod (fun _ => sq_nonneg _) _ _ fun i _ => ?_
  let j := G.outerEdge C i.1
  have hy := (edge_energy (H := h+r) (T := t+s) G C v
    (Finset.mem_compl.mp j.prop) (ht j)).y i.2
  have hn := hy.const_mul (-1)
  simp only [neg_one_mul] at hn
  exact hn

variable (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (a : TestForm n (h+r) (t+s))

def restLinear (I : Finset (PosDir n (h+r) (t+s))) :
    Grassmann (Dir D m h t r s) →ₗ[ℂ] ℂ :=
  coeff Finset.univ ∘ₗ LinearMap.mulLeft ℂ
    (involute (pullForm D m h t r s (monomial I)) *
      ExteriorAlgebra.map (innerForms D G C h t r s) y)

theorem expand_external (ht : ∀ e, 0 < τ e) (x : Positions n (h+r) (t+s)) :
    externalTest D G C u (a x) (x,τ) y =
      ∑ I, Form.coeff I a x * weights G τ (spectatorsList G C) x *
        (edgeSign G C (h+r+(t+s)) * outsideShift G C u (x,τ) *
          restLinear D G C y I (vectors D G h t r s τ (spectatorsList G C) x)) := by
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
        (fun x => externalTest D G C u (a x) (x,τ) y) := by
  obtain ⟨v,K,hK,hv⟩ := ha.2.2
  obtain ⟨b,hb,hw⟩ := view_bound (H := h+r) (T := t+s) G C v ht
  refine ⟨v,b/2,half_pos hb,fun y => ?_⟩
  simp_rw [expand_external D G C u y a ht]
  refine Enveloped.sum _ _ fun I _ => ?_
  have hf : Enveloped (fun x => Real.exp (-Space.esq (x v))) (Form.coeff I a) := by
    simpa only [quad_pin,Pi.one_apply,div_one] using
      enveloped_of_support (ha.1 I) (ha.2.1 I) v hK
        (fun x hx => by simp [Form.coeff,hv x hx]) (τ := 1) zero_lt_one
  have he := weights_test (H := h+r) (T := t+s) G C v τ (show 0 < b/4 by positivity)
    ht (spectatorsList G C) (fun i hi => (mem_spectators G C i).mp hi)
  have hz := (((shift_slow (t := t) (s := s) G C u v ht).const_mul
      (edgeSign G C (h+r+(t+s)))).mul
      (vectors_slow D G C v ht (restLinear D G C y I))) (b/4) (by positivity)
  refine ((hf.mul he).mul hz).weaken (fun x => by positivity) (fun x => ?_)
  rw [← mul_assoc, mul_assoc (_ * ‖_‖)]
  refine (mul_le_mul_of_nonneg_right (hw x) (by positivity)).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

end HTProof.Graph.Defect
end
