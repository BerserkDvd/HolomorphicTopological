module

public import HTProof.Universal.DefectExteriorTest
public import HTProof.Universal.IntrinsicSeparate

/-!
# Gaussian bounds for the exterior test form, with defect edges

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph `G` with defect edges, and fix positive times. The test form times the propagators outside
`G[C]` is called the exterior test form. It is a linear functional on the forms of the induced graph
(`externalTest`), and its value at a fixed form `y` is a smooth function of the positions. All
derivatives of this function are bounded by multiples of `exp (-c * energy)`, that is, by a Gaussian
in the position of one vertex `v` and in the relative positions of the ends of the edges outside
`G[C]` (`external_bound`). The vertex `v` and the constant `c > 0` do not depend on `y`.

For the proof the product of the propagators outside `G[C]` is written as a Gaussian factor times a
product of one-forms (`outside_vectors`). The coefficients of this product and all their derivatives
are bounded by multiples of `exp (c * energy)`, for every `c > 0` (`vectors_slow`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r)) {τ : Times m} (v : Fin n)

/-- The product of the one-forms of the propagators of the edges in the list `l`, at the positions
`x` and the times `τ`, restricted to the configurations with the vertices `D` on the defect. -/
def exteriorVectors (h t r s : ℕ) (τ : Times m) (l : List (Fin m)) (x : Positions n (h+r) (t+s)) :=
  (l.map fun e => ((vectors D G E (x,τ) e).map (ExteriorAlgebra.ι ℂ)).prod).prod

/-- The product of the constants `adjust` over the edges outside `G[C]`. -/
def correction (t s : ℕ) := ((spectatorsList G C).map (adjust E t s)).prod

/-- The product of the propagators outside `G[C]` is the product of their Gaussian factors, with a
constant, times the product of their one-forms. -/
theorem outside_vectors (x : Positions n (h+r) (t+s)) :
    outside D G E C (x,τ) =
      (correction G E C t s * weights G τ (spectatorsList G C) x) •
        exteriorVectors D G E h t r s τ (spectatorsList G C) x := by
  unfold outside weights exteriorVectors correction
  induction spectatorsList G C with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    rw [smul_mul_smul_comm,mul_mul_mul_comm (adjust E t s i)]
    rfl

private theorem along_energy {e : Fin m} (he : e ∉ G.edgeSet C) (ht : ∀ e, 0 < τ e) :
    ∃ f : Positions n (h+r) (t+s) →L[ℝ] Space h t,
      Energy (energy G C v) f (τ e) ∧
      ∀ x, along h t r s (G.edgeMap e (x,τ)) = (f x,τ e) := by
  let f := (ContinuousLinearMap.fst ℝ (Space h t) ℝ).comp
    ((along h t r s).comp ((ContinuousLinearMap.inl ℝ _ ℝ).comp (delta G (h+r) (t+s) e)))
  refine ⟨f,⟨ht e,fun _ => sq_nonneg _,fun x => ?_⟩,fun _ => rfl⟩
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _) ((edge_energy G C v he (ht e)).bound x)
  rw [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg (norm_nonneg _),
    pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact ⟨fun i => (norm_le_pi_norm (delta G (h+r) (t+s) e x).1 (Fin.castAdd r i)).trans
    (norm_fst_le _),fun i => (norm_le_pi_norm (delta G (h+r) (t+s) e x).2 (Fin.castAdd s i)).trans
    (norm_snd_le _)⟩

/-- All derivatives of the coefficients of the product of the one-forms are bounded by multiples of
`exp (c * energy)`, for every `c > 0`. -/
theorem vectors_slow (ht : ∀ e, 0 < τ e) :
    SlowForm (energy G C v) (exteriorVectors D G E h t r s τ (spectatorsList G C)) := by
  unfold exteriorVectors
  refine SlowForm.list_prod (fun x => sq_nonneg _) _ _ fun e he => ?_
  have hn := (mem_spectators G C e).mp he
  by_cases hi : e ∈ E
  · obtain ⟨f,hf,hφ⟩ := along_energy (h := h) (t := t) (r := r) (s := s) G C v hn ht
    simp only [vectors,hi,↓reduceIte]
    exact hf.vectors (frame D m h t r s) ((along h t r s).comp (G.edgeMap e)) (fun x => (x,τ)) hφ
  · simp only [vectors,hi,↓reduceIte]
    exact (edge_energy G C v hn (ht e)).vectors
      (frame D m h t r s) (G.edgeMap e) (fun x => (x,τ)) (fun _ => rfl)

variable (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (a : TestForm n (h+r) (t+s))

/-- The value of the exterior test form at `y` as a sum over the coefficients of the test form. -/
theorem expand_external (x : Positions n (h+r) (t+s)) :
    externalTest D G E C u (a x) (x,τ) y =
      ∑ I, Form.coeff I a x * weights G τ (spectatorsList G C) x *
        ((edgeSign G E C h t r s * correction G E C t s) * outsideShift G C u (x,τ) *
          restLinear D G C y I (exteriorVectors D G E h t r s τ (spectatorsList G C) x)) := by
  have he : a x = ∑ I, Form.coeff I a x • monomial I := (monomial.sum_repr (a x)).symm
  rw [he,externalTest,outside_vectors D G E C]
  simp only [restLinear,LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,
    LinearMap.smul_apply,AlgHom.toLinearMap_apply,map_sum,map_smul,smul_eq_mul,Finset.sum_mul,
    smul_mul_assoc,mul_smul_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Gaussian bounds for the exterior test form.** At fixed positive times there are a vertex `v`
and a constant `c > 0`, the same for all forms `y` of the induced graph, such that all derivatives
are bounded by multiples of `exp (-c * energy)`. -/
theorem external_bound (ha : IsTestData a) (ht : ∀ e, 0 < τ e) :
    ∃ (v : Fin n) (c : ℝ), 0 < c ∧
      ∀ y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s),
      Enveloped (fun x => Real.exp (-c * energy G C v x))
        (fun x => externalTest D G E C u (a x) (x,τ) y) := by
  obtain ⟨v,K,hK,hv⟩ := ha.2.2
  obtain ⟨b,hb,hw⟩ := view_bound (H := h+r) (T := t+s) G C v ht
  refine ⟨v,b/2,half_pos hb,fun y => ?_⟩
  simp_rw [expand_external D G E C u y a]
  refine Enveloped.sum _ _ fun I _ => ?_
  have hf : Enveloped (fun x => Real.exp (-Space.esq (x v))) (Form.coeff I a) := by
    simpa only [quad_pin,Pi.one_apply,div_one] using
      enveloped_of_support (ha.1 I) (ha.2.1 I) v hK
        (fun x hx => by simp [Form.coeff,hv x hx]) (τ := 1) zero_lt_one
  have he := weights_test (H := h+r) (T := t+s) G C v τ (show 0 < b/4 by positivity)
    ht (spectatorsList G C) (fun i hi => (mem_spectators G C i).mp hi)
  have hz := (((shift_slow (t := t) (s := s) G C u v ht).const_mul
      ((edgeSign G E C h t r s * correction G E C t s))).mul
      (vectors_slow D G E C v ht (restLinear D G C y I))) (b/4) (by positivity)
  refine ((hf.mul he).mul hz).weaken (fun x => by positivity) (fun x => ?_)
  rw [← mul_assoc, mul_assoc (_ * ‖_‖)]
  refine (mul_le_mul_of_nonneg_right (hw x) (by positivity)).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

end HTProof.Graph.Defect.Intrinsic
end
