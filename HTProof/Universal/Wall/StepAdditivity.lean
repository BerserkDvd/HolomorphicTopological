module

public import HTProof.Universal.Wall.Limits

/-!
# The values of graphs are linear in the products of step functions

Layer U, for statement D13 of `SPEC.md`. For a graph with `n` vertices the test form is multiplied
by the product of `n` step functions of the height. If this product is a finite linear combination
of other such products (`IsCombination`), the value and the anomaly of the graph are the same linear
combination (`TestIntegral.step_sum`, `Diagram.step_sum`). The reason is that the integrals converge
absolutely (`value_steps`, `face_steps`). The step functions are not differentiated in the anomaly.

The product of the step functions depends only on the set of the vertices above the wall
(`aboveWall`). It is measurable and bounded (`weight_measurable`, `weight_bounded`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory
open scoped Classical

variable {h t n : ℕ}

/-! ### Products of step functions -/

/-- For each vertex, whether it is above the wall. -/
def aboveWall (x : Fin n → Space (h+0) (t+1)) : Fin n → Bool := fun v => decide (0 < height (x v))

theorem measurable_aboveWall : Measurable (aboveWall (h := h) (t := t) (n := n)) := by
  refine measurable_pi_iff.mpr fun v => measurable_to_bool ?_
  convert measurableSet_lt (measurable_const (a := (0 : ℝ)))
    (heightMap.comp (positionOf v)).continuous.measurable using 1
  ext x
  exact decide_eq_true_iff

theorem weight_measurable (f : (Fin n → Bool) → ℂ) :
    Measurable fun x : Fin n → Space (h+0) (t+1) => f (aboveWall x) :=
  (measurable_of_finite f).comp measurable_aboveWall

theorem weight_bounded (f : (Fin n → Bool) → ℂ) :
    ∃ C : ℝ, ∀ x : Fin n → Space (h+0) (t+1), ‖f (aboveWall x)‖ ≤ C :=
  ⟨∑ r, ‖f r‖, fun _ => Finset.single_le_sum (f := fun r => ‖f r‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ _)⟩

/-- The product of the step functions of `n` vertices, for given sides of the wall. -/
def Steps.product (s : Steps) (r : Fin n → Bool) : ℂ := ∏ v : Fin n, s v (r v)

variable {κ : Type} [Fintype κ] {c : κ → ℂ} {s : κ → Steps} {s₀ : Steps}

/-- The product of the step functions `s₀` of `n` vertices is the linear combination with the
coefficients `c` of the products of the step functions `s k`. -/
def IsCombination (n : ℕ) (c : κ → ℂ) (s : κ → Steps) (s₀ : Steps) : Prop :=
  ∀ r : Fin n → Bool, s₀.product r = ∑ k, c k * (s k).product r

/-- The forms with the step functions are the same linear combinations, and so are the terms with
the differential. -/
theorem stepMap_sum (hs : IsCombination n c s s₀) (a : TestForm n (h+0) (t+1)) :
    stepMap s₀ n a = ∑ k, c k • stepMap (s k) n a ∧
      stepDifferential s₀ n a = ∑ k, c k • stepDifferential (s k) n a := by
  have h1 (a : TestForm n (h+0) (t+1)) : stepMap s₀ n a = ∑ k, c k • stepMap (s k) n a := by
    funext x
    refine (congrArg (· • a x) (hs (aboveWall x))).trans ?_
    rw [Finset.sum_smul, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => mul_smul _ _ _
  simp only [stepDifferential_eq]
  exact ⟨h1 a, h1 _⟩

/-! ### The value and the anomaly -/

variable {L : ℝ}

open Graph.Defect.Intrinsic in
/-- The value and the anomaly of any connected graph with a vertex in the bulk are linear in the
products of the step functions. -/
theorem Graph.Defect.Intrinsic.IsWick.step_sum {V : TestForm n (h+0) (t+1) → ℂ}
    {A : TestForm n (h+0) (t+1) → TestForm n (h+0) (t+1) → ℂ} (hV : IsWick L V A) (hL : 0 < L)
    {a : TestForm n (h+0) (t+1)} (ha : IsTestData a) (hs : IsCombination n c s s₀) :
    V (stepMap s₀ n a) = ∑ k, c k * V (stepMap (s k) n a) ∧
      A (stepMap s₀ n a) (stepDifferential s₀ n a) =
        ∑ k, c k * A (stepMap (s k) n a) (stepDifferential (s k) n a) := by
  obtain ⟨M, _, D, G, E, u, c₁, c₂, hg, hE, hu, hV, hA⟩ := hV
  have h1 (k : κ) := value_steps (u := u) hL ha hg hE hu (s k)
  have h2 : wickFaces D G E u (stepMap s₀ n a) L =
      ∑ k, c k * wickFaces D G E u (stepMap (s k) n a) L := by
    cases M with
    | zero => simp [wickFaces]
    | succ M =>
      rw [(stepMap_sum hs a).1]
      exact wickFaces_sum c fun k _ e => face_steps hL ha hg hE hu e (s k)
  simp only [hV, hA, wickAnomaly, h2]
  rw [(stepMap_sum hs a).1, (stepMap_sum hs a).2, (fixedValue_sum c fun k _ => (h1 k).1).2.2,
    (fixedValue_sum c fun k _ => (h1 k).2).2.2]
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- **The value and the anomaly of a graph with bulk vertices are linear in the products of the step
functions.** -/
theorem TestIntegral.step_sum (d : TestIntegral (h+0) (t+1)) (hs : IsCombination d.size c s s₀)
    (hL : 0 < L) : d.valueWith (stepMap s₀) L = ∑ k, c k * d.valueWith (stepMap (s k)) L ∧
      d.anomalyWith (stepMap s₀) (stepDifferential s₀) L =
        ∑ k, c k * d.anomalyWith (stepMap (s k)) (stepDifferential (s k)) L := by
  simp only [valueWith_eq, anomalyWith_eq]
  exact (isWick hL d).step_sum hL d.form_test hs

/-- **The value and the anomaly of a graph with vertices of both kinds are linear in the products of
the step functions.** -/
theorem Graph.Defect.Intrinsic.Diagram.step_sum (d : Diagram h t 0 1)
    (hs : IsCombination d.n c s s₀) (hL : 0 < L) :
    d.valueWith (stepMap s₀) L = ∑ k, c k * d.valueWith (stepMap (s k)) L ∧
      d.anomalyWith (stepMap s₀) (stepDifferential s₀) L =
        ∑ k, c k * d.anomalyWith (stepMap (s k)) (stepDifferential (s k)) L :=
  (d.isWick hL).step_sum hL d.test hs

end HTProof
end
