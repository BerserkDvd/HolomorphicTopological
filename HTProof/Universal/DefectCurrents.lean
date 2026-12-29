module

public import HTProof.Universal.DefectMoments
public import HTProof.Universal.DefectSlices

/-!
# Integration by parts in the positions

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). A *moment* is the integral over
the positions of a function `f` times the Gaussian weights of the two graphs along and normal to the
defect and times products of the functions `y_e^a` and `s_e^b` of the edges. A function `y_e^a` can
be removed by integration by parts, and then a holomorphic derivative acts on `f`. The reason is
that the `y_e^a` are linear combinations of their signed sums over the edges at the vertices, and
the Gaussian weight times such a sum is, up to a sign, a holomorphic derivative of the weight. The
coefficients of these linear combinations are a matrix as in `Graph.IsResponse`.

The derivatives act in the tangential position of every vertex except the last one
(`moment_tangent`), or in the normal position of every vertex which is not on the defect
(`moment_normal`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory
variable {n p m h t r s k l : ℕ} {G : Graph (n+1) m} {B : Graph (p+1) m}
  {u : Times m} {C : Fin m → Fin n → ℂ} {E : Fin m → Fin p → ℂ}

/-- Integration by parts for one function `y_e^a` in a graph whose last vertex is fixed at zero. -/
theorem pinned_current (hB : B.IsResponse u E)
    {a : Fin r} {Ψ : GraphSpace p m r s → ℂ} (hΨ : B.IsWeight u a Ψ)
    {f : (Fin p → Space r s) → ℂ} (hf : B.Tame u f) (e : Fin m) :
    ∫ x, f x * (yCoord a (B.anchoredEdgeMap e (x, u)) * Ψ (x, u)) =
      ∑ v : Fin p, E e v * ∫ x, wirt v a f x * Ψ (x, u) := by
  have hi (v : Fin p) : Integrable
      (fun x => f x * (B.shiftFun v a (x, u) * Ψ (x, u))) volume := by
    simp only [Graph.shiftFun, Finset.sum_mul, Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => ?_
    refine ((hΨ.integrable_mul_yCoord hf i).const_mul
      (B.incidence i v : ℂ)).congr (.of_forall fun x => ?_)
    ring
  simp only [← hΨ.integral_shiftFun hf, ← integral_const_mul]
  rw [← integral_finsetSum _ fun v _ => (hi v).const_mul (E e v)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [hB.yCoord_eq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- Integration by parts for the first of the functions `y_e^a` which are given by the word `w`, in
the normal positions. -/
theorem pinned_step (hB : B.IsResponse u E) (hu : ∀ i, 0 < u i)
    {b : Positions p r s → ℂ} (hf : B.Tame u b)
    (w : Fin (l+1) → Fin m × Fin r) (S : Finset (Fin m × Fin s)) :
    ∫ y, b y * kernel B w S u y =
      ∑ j, E (w 0).1 j * ∫ y, wirt j (w 0).2 b y * kernel B (Fin.tail w) S u y := by
  have hΨ := B.isWeight_ysProd hu (w 0).2 Finset.univ (Fin.tail w) S
  unfold kernel
  rw [← pinned_current hB hΨ hf (w 0).1]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [ysProd, Fin.prod_univ_succ, Fin.tail]
  ring

/-- Fubini: the integral over all positions, with the normal positions first. -/
theorem inner_normal {F : JointSpace n p h t r s → ℂ} (hi : Integrable F volume) :
    (∫ z, F z) = ∫ x, ∫ y, F (x,y) := integral_prod _ hi

/-- Fubini: the integral over all positions, with the tangential positions first. -/
theorem inner_tangent {F : JointSpace n p h t r s → ℂ} (hi : Integrable F volume) :
    (∫ z, F z) = ∫ y, ∫ x, F (x,y) := integral_prod_symm _ hi

variable {v : Fin (n+1)} {f : JointSpace (n+1) p h t r s → ℂ}
  (hg : G.Connected) (hb : B.Connected) (hu : ∀ i, 0 < u i)
  (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)
  (R : Finset (Fin m × Fin t)) (S : Finset (Fin m × Fin s))
include hg hb hu hf

/-- The integrand of a moment is absolutely integrable at positive times. -/
theorem fibre (q : Fin k → Fin m × Fin h) (w : Fin l → Fin m × Fin r) :
    Integrable (integrandMoment G.lift B q w R S f u) volume :=
  moment_fibre q w R S (pin v) (hg.lift_append_pin v) hb (fun _ => one_pos) hu hf

/-- **Integration by parts in the normal positions** removes the first function `y_e^a` for a normal
direction `a`. Instead a holomorphic derivative `normalDeriv` acts on `f`, with the coefficients
`E`. -/
theorem moment_normal (hB : B.IsResponse u E)
    (q : Fin k → Fin m × Fin h) (w : Fin (l+1) → Fin m × Fin r) :
    moment G.lift B q w R S f u =
      ∑ j, E (w 0).1 j * moment G.lift B q (Fin.tail w) R S (normalDeriv j (w 0).2 f) u := by
  have hi (j) := fibre hg hb hu (f := normalDeriv j (w 0).2 f) (holo_test _ hf) R S q (Fin.tail w)
  unfold moment
  rw [inner_normal (fibre hg hb hu hf R S q w)]
  simp_rw [fun j => inner_normal (hi j)]
  conv_rhs => arg 2; ext j; rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (hi j).integral_prod_left.const_mul (E (w 0).1 j)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he := pinned_step hB hu (pinned_tame hb hu (second_slice hf x)) w S
  simp_rw [normal_slice hf] at he
  simp only [integrandMoment,integral_mul_const,he,Finset.sum_mul]
  simp only [mul_assoc]

/-- **Integration by parts in the tangential positions** removes the first function `y_e^a` for a
direction `a` along the defect. Instead a holomorphic derivative `tangential` acts on `f`, with the
coefficients `C`. -/
theorem moment_tangent (hG : G.IsResponse u C)
    (q : Fin (k+1) → Fin m × Fin h) (w : Fin l → Fin m × Fin r) :
    moment G.lift B q w R S f u =
      ∑ j : Fin n, C (q 0).1 j *
        moment G.lift B (Fin.tail q) w R S (tangential j.castSucc (q 0).2 f) u := by
  have hi (j : Fin n) := fibre hg hb hu (f := tangential j.castSucc (q 0).2 f)
    (holo_test _ hf) R S (Fin.tail q) w
  unfold moment
  rw [inner_tangent (fibre hg hb hu hf R S q w)]
  simp_rw [fun j => inner_tangent (hi j)]
  conv_rhs => arg 2; ext j; rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (hi j).integral_prod_right.const_mul (C (q 0).1 j)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he := G.testMoment_succ hG hu (G.lift_tame hg hu (v₀ := v) (first_slice hf y)) q R
  simp_rw [tangent_slice hf] at he
  have hs (b : JointSpace (n+1) p h t r s → ℂ) {i : ℕ} (a : Fin i → Fin m × Fin h) :
      (∫ x, integrandMoment G.lift B a w R S b u (x,y)) =
        G.testMoment (fun x => b (x,y)) a R u * kernel B w S u y := by
    rw [testMoment,← integral_mul_const]
    exact integral_congr_ae (.of_forall fun _ => mul_right_comm _ _ _)
  simp only [hs,he,Finset.sum_mul,mul_assoc]

end HTProof.Graph.Defect
end
