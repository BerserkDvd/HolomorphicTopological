module

public import HTProof.Universal.DefectExteriorTest
public import HTProof.Universal.DefectSecondTrace

/-!
# The integrand with a marked edge as a functional on the forms of an induced graph

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). The differential of the Schwinger
time of an edge `ω`, the *marked edge*, is inserted into the integrand of a graph. The top
coefficient of the product is, up to a sign, the integrand on the face of a box of times where the
time of `ω` is fixed. The statements are those of `DefectSeparate.lean` and
`DefectExteriorTest.lean` with this additional differential. Statements of this kind are in the
namespace `Rim`.

Let `C` be a set of vertices. An edge is in `C` if both its ends are, and outside `C` otherwise. Let
the differential of the time of an edge in `C` be inserted as well. The integrand is then the value
of a linear functional `externalTest` at the form `pulse` of the graph induced on `C`
(`trace_inside`, `field_inside`). The functional contains the test form, the propagators and the
derivatives of the edges outside `C`, and the differential of the time of `ω`. It does not depend on
the times of the edges in `C` (`externalTest_eq`). At fixed positive times its values, with all
derivatives in the positions, have Gaussian bounds in the position of one vertex and in the
differences along the edges outside `C` (`external_bound`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {n m k h t r s : ℕ} (ω : Fin m) (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r))

/-- The linear functional on the forms of the graph induced on `C` which contains the rest of the
integrand at the configuration `p`: the constant test form `a`, the propagators and the derivatives
of the edges outside `C`, and the differential of the time of the marked edge `ω`. Its value is the
top coefficient. -/
def externalTest (a : Grassmann (PosDir n (h+r) (t+s))) (p : X n m h t r s) :
    Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s) →ₗ[ℂ] ℂ :=
  (edgeSign G C (h+r+(t+s)) * outsideShift G C u p) •
    (coeff Finset.univ ∘ₗ LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec ω))) ∘ₗ
      LinearMap.mulRight ℂ (outside D G C p) ∘ₗ
      LinearMap.mulLeft ℂ (involute (pullForm D m h t r s a)) ∘ₗ
      (ExteriorAlgebra.map (innerForms D G C h t r s)).toLinearMap)

/-- The functional `externalTest` does not depend on the times of the edges in `C`. -/
theorem externalTest_eq {p q : X n m h t r s} (hx : p.1 = q.1)
    (ht : ∀ e ∉ G.edgeSet C, p.2 e = q.2 e) (hp : ∀ e ∉ G.edgeSet C, 0 < p.2 e)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    externalTest ω D G C u a p = externalTest ω D G C u a q := by
  rw [externalTest,externalTest,outside_eq D G C hx ht hp,outsideShift_eq G C u hx ht]

/-- The integrand with the differentials of the times of `ω` and of an edge in `C`, for a constant
test form, is the value of the functional `externalTest` at the form `pulse` of the induced
graph. -/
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

/-- The component `Second.field` of the current with the differentials of the times of `ω` and of an
edge in `C` is the value of `externalTest` at the form `pulse` of the induced graph, times the power
of `π` in the volume of the positions. -/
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

/-- The functional `externalTest` without the Gaussians and the derivatives of the edges outside
`C`, for the monomial `I` of the test form and the form `y` of the induced graph. It is a linear
function of the product of the one-forms in the propagators of these edges. -/
def restLinear (I : Finset (PosDir n (h+r) (t+s))) :
    Grassmann (Dir D m h t r s) →ₗ[ℂ] ℂ :=
  coeff Finset.univ ∘ₗ LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec ω))) ∘ₗ
    LinearMap.mulLeft ℂ
    (involute (pullForm D m h t r s (monomial I)) *
      ExteriorAlgebra.map (innerForms D G C h t r s) y)

/-- The value of `externalTest` as a sum over the monomials of the test form, with the Gaussians of
the edges outside `C` as factors. -/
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

/-- **The bound for the functional `externalTest`.** At fixed positive times there is a vertex `v`
such that the values of `externalTest`, with all their derivatives in the positions, are bounded by
multiples of a Gaussian in the position of `v` and in the differences along the edges outside `C`
(`energy`). -/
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
