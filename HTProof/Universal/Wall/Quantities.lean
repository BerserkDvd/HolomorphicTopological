module

public import HTProof.Universal.IntrinsicBinary
public import HTProof.Universal.Wall.Limits
public import HTProof.Universal.Wall.StepAdditivity
public import HTProof.Universal.Wall.WeightCongruence

/-!
# The value and the anomaly of a graph

Layer U, for statement D13 of `SPEC.md`. Two numbers belong to a graph at the scale `L`. Its value
enters the effective action, and its anomaly enters the left side of the master equation. The sums
over graphs of both kinds have the same properties, with the same proofs. So a `Quantity` is one of
the names `value` and `anomaly`, and statements are made for every `q : Quantity`.

The number `q` of a graph is defined with the test form `M a` in place of the test form `a` of the
graph, and with a form `M' a` which is taken for the differential of `M a`: it is `q.graph M M' L`
for graphs with bulk vertices only and `q.diagram M M' L` for graphs with vertices of both kinds.
For step functions `s v` of the heights of the vertices `v` it is `q.stepGraph s L` and
`q.stepDiagram s L`. Then

* constant factors at the vertices come out as their product (`graph_const`);
* the numbers are linear in the product of the step functions (`stepGraph_sum`, `stepDiagram_sum`);
* they are zero if the product of the propagators is zero (`diagram_zero`);
* let every letter `P(∂) e` at a vertex stand for the function `letterWeight` of its position. This
  is the value of the letter on the test function `plateau L j m k` plus the function which a leaf
  on the wall gives. For `k → ∞` it becomes the number `P(0) (m + j/2)` above the wall,
  `P(0) (m - j/2)` below it and `P(0) m` on it (`graph_letters`, `diagram_letters`, and
  `plane_letters` for graphs with all vertices on the wall).
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory Filter Topology
open Graph.Defect.Intrinsic (Diagram)
open scoped Classical

/-- **The two numbers of a graph**: its value, for the effective action, and its anomaly, for the
left side of the master equation. -/
inductive Quantity
  | value
  | anomaly

namespace Quantity

variable {H T h t r s : ℕ} (q : Quantity)

/-- The sign of a graph with `m` edges in the dimension `d`, for the order of the propagators in
Wick's theorem. -/
def order (d m : ℕ) : ℂ := match q with
  | value => wickOrder d m
  | anomaly => masterOrder d m

/-- The value or the anomaly of a graph with bulk vertices only, with the test form `M a`. In the
anomaly `M' a` is taken for its differential. -/
def graph (M M' : FormMap H T) (L : ℝ) : TestIntegral H T → ℂ := match q with
  | value => TestIntegral.valueWith M L
  | anomaly => TestIntegral.anomalyWith M M' L

/-- The value or the anomaly of a graph with bulk vertices only, with its own test form. -/
def smooth (L : ℝ) : TestIntegral H T → ℂ := match q with
  | value => TestIntegral.effective L
  | anomaly => TestIntegral.insertion L

/-- The value or the anomaly of a graph with vertices of both kinds, with the test form `M a`. -/
def diagram (M M' : FormMap (h+r) (t+s)) (L : ℝ) (d : Diagram h t r s) : ℂ := match q with
  | value => d.valueWith M L
  | anomaly => d.anomalyWith M M' L

/-- The value or the anomaly of a graph with bulk vertices, where the vertex `v` has the step
function `s v` of the height. -/
abbrev stepGraph (s : Steps) (L : ℝ) : TestIntegral (h+0) (t+1) → ℂ :=
  q.graph (stepMap s) (stepDifferential s) L

/-- The value or the anomaly of a graph with vertices of both kinds and with step functions. -/
abbrev stepDiagram (s : Steps) (L : ℝ) : Diagram h t 0 1 → ℂ :=
  q.diagram (stepMap s) (stepDifferential s) L

/-! ### Weights at the vertices -/

theorem graph_id (hd : 0 < H+T) {L : ℝ} (hL : 0 < L) (d : TestIntegral H T) :
    q.graph .id .d L d = q.smooth L d := by
  cases q
  · cases d <;> rfl
  · exact d.anomalyWith_id hd hL

/-- Only the product of the weights matters, almost everywhere. -/
theorem graph_weight {W W' : ℕ → Space H T → ℂ} {c : ℕ → ℂ} (hW : ∀ n, ∀ᵐ x : Fin n → Space H T,
      ∏ v : Fin n, W v (x v) = c n * ∏ v : Fin n, W' v (x v)) (L : ℝ) (d : TestIntegral H T) :
    q.graph (weightMap W) (weightDifferential W 0) L d =
      c d.size * q.graph (weightMap W') (weightDifferential W' 0) L d := by
  cases q
  exacts [d.valueWith_weight hW L, d.anomalyWith_weight hW L]

/-- Only the product of the weights matters, almost everywhere. -/
theorem diagram_weight (d : Diagram h t r s) {W W' : ℕ → Space (h+r) (t+s) → ℂ} {c : ℂ}
    (hW : ∀ᵐ z : Graph.Defect.JointSpace d.n d.Dᶜ.card h t r s,
      ∏ v : Fin d.n, W v (Graph.Defect.merge d.D h t r s z v) =
        c * ∏ v : Fin d.n, W' v (Graph.Defect.merge d.D h t r s z v)) (L : ℝ) :
    q.diagram (weightMap W) (weightDifferential W 0) L d =
      c * q.diagram (weightMap W') (weightDifferential W' 0) L d := by
  cases q
  exacts [d.valueWith_weight hW L, d.anomalyWith_weight hW L]

/-- **Constant factors at the vertices** come out as their product. -/
theorem graph_const (hd : 0 < H+T) {L : ℝ} (hL : 0 < L) (w : ℕ → ℂ) (d : TestIntegral H T) :
    q.graph (weightMap fun v _ => w v) (weightDifferential (fun v _ => w v) 0) L d =
      (∏ v : Fin d.size, w v) * q.smooth L d := by
  have h1 : weightMap (fun _ (_ : Space H T) => (1 : ℂ)) = .id := by
    funext n a x
    simp [weightMap, FormMap.id]
  have h2 : weightDifferential (fun _ (_ : Space H T) => (1 : ℂ)) 0 = .d := by
    funext n a
    rw [weightDifferential_zero, h1]
    rfl
  rw [q.graph_weight (W' := fun _ _ => 1) (c := fun n => ∏ v : Fin n, w v)
    (fun n => .of_forall fun x => by simp) L d, h1, h2, q.graph_id hd hL]

/-- If the product of the propagators of a graph is zero, so are its value and its anomaly, for
every test form. -/
theorem diagram_zero {d : Diagram h t r s} (hv : ¬ d.Survives) (M M' : FormMap (h+r) (t+s)) {L : ℝ}
    (hL : 0 < L) : q.diagram M M' L d = 0 := by
  cases q
  · exact d.value_zero hv _ L
  have h1 (e : Fin (d.m+1)) : ∫ x in Graph.Defect.cube d.m L, d.upperWith M L e x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have h2 := insertNth_pos e hL fun i => (hu i (Set.mem_univ _)).1
    have hz (z : Graph.Defect.JointSpace d.n d.Dᶜ.card h t r s) :
        Graph.Defect.Intrinsic.product d.D d.G d.E h t r s 0
          (Graph.Defect.ambient d.D (z, Fin.insertNth (α := fun _ => ℝ) e L u)) = 0 :=
      by_contra fun hn => hv ⟨_, Graph.Defect.on_ambient d.D (z, _), h2, 0, hn⟩
    simp only [Diagram.upperWith, Graph.Defect.face, Graph.Defect.integratePos,
      Graph.Defect.Intrinsic.density, hz, mul_zero, map_zero, integral_zero]
  refine (congrArg₂ (· - ·) (Finset.sum_eq_zero fun e _ => h1 e)
    (congrArg (_ * ·) (d.value_zero hv _ L))).trans ?_
  rw [mul_zero, sub_zero]

/-! ### Step functions of the heights -/

section Steps

variable {ι : Type} [Fintype ι] {c : ι → ℂ} {s : ι → Steps} {s₀ : Steps} {L : ℝ} (hL : 0 < L)

include hL

/-- **Linearity in the product of the step functions**, for graphs with bulk vertices only. -/
theorem stepGraph_sum (d : TestIntegral (h+0) (t+1)) (hs : IsCombination d.size c s s₀) :
    q.stepGraph s₀ L d = ∑ k, c k * q.stepGraph (s k) L d := by
  cases q
  exacts [(d.step_sum hs hL).1, (d.step_sum hs hL).2]

/-- **Linearity in the product of the step functions**, for graphs with vertices of both kinds. -/
theorem stepDiagram_sum (d : Diagram h t 0 1) (hs : IsCombination d.n c s s₀) :
    q.stepDiagram s₀ L d = ∑ k, c k * q.stepDiagram (s k) L d := by
  cases q
  exacts [(d.step_sum hs hL).1, (d.step_sum hs hL).2]

end Steps

/-! ### Letters at the vertices -/

section Letters

/-- The product of the numbers `P(0) c` for the letters `P(∂) e` of a list: the value of these
letters for the constant function `e = c`. -/
def lettersValue (S : List (MvPolynomial (Fin H) ℂ)) (c : ℂ) : ℂ :=
  (S.map fun P => MvPolynomial.constantCoeff P * c).prod

variable (m j : ℂ) {L : ℝ} (hL : 0 < L) (S : ℕ → List (MvPolynomial (Fin (h+0)) ℂ)) {s : Steps}

/-- Away from the wall the value `m + ½ j sign u` of `e` is `m + j/2` or `m - j/2`. -/
theorem stepValue_side {x : Space (h+0) (t+1)} (hx : height x ≠ 0) :
    stepValue j m x = if decide (0 < height x) = true then m + j/2 else m - j/2 := by
  rw [stepValue]
  rcases lt_or_gt_of_ne hx with h1 | h1
  · rw [sign_neg h1, decide_eq_false h1.not_gt, ite_eq_right Bool.false_ne_true,
      SignType.coe_neg_one]
    push_cast
    ring
  · rw [sign_pos h1, decide_eq_true h1, ite_eq_left rfl, SignType.coe_one]
    push_cast
    ring

include hL

/-- **The letters become step functions**, for graphs with bulk vertices only. -/
theorem graph_letters (hs : ∀ v b, s v b =
      lettersValue (S v) (if b = true then m + j/2 else m - j/2)) (d : TestIntegral (h+0) (t+1)) :
    Tendsto (fun k => q.graph (lettersMap L j (plateau L j m k) S)
      (lettersDifferential L j (plateau L j m k) S) L d) atTop (𝓝 (q.stepGraph s L d)) := by
  have h1 : q.graph (weightMap (limitWeight j m S)) (weightDifferential (limitWeight j m S) 0) L d =
      q.stepGraph s L d := by
    refine (q.graph_weight (c := fun _ => 1) (fun n => ?_) L d).trans (one_mul _)
    filter_upwards [ae_all_iff.mpr fun v => (TestIntegral.allPositions_onWall (h := h) (t := t)
      n).ne_zero v (Finset.notMem_empty v)] with x hx
    rw [one_mul]
    exact Finset.prod_congr rfl fun v _ => (congrArg (lettersValue (S v))
      (stepValue_side m j (hx v))).trans (hs v _).symm
  rw [← h1]
  cases q
  exacts [(d.letters_tendsto hL m j S).1, (d.letters_tendsto hL m j S).2]

/-- **The letters become step functions**, for graphs with vertices of both kinds. At a vertex on
the wall they become the number `P(0) m`. -/
theorem diagram_letters (d : Diagram h t 0 1) (hs : ∀ v : Fin d.n, v ∉ d.D → ∀ b,
      s v b = lettersValue (S v) (if b = true then m + j/2 else m - j/2))
    (hs' : ∀ v : Fin d.n, v ∈ d.D → s v false = lettersValue (S v) m) :
    Tendsto (fun k => q.diagram (lettersMap L j (plateau L j m k) S)
      (lettersDifferential L j (plateau L j m k) S) L d) atTop (𝓝 (q.stepDiagram s L d)) := by
  have hD := Graph.Defect.Intrinsic.merge_onWall (h := h) (t := t) d.D
  have h1 : q.diagram (weightMap (limitWeight j m S)) (weightDifferential (limitWeight j m S) 0) L
      d = q.stepDiagram s L d := by
    refine (q.diagram_weight d (c := 1) ?_ L).trans (one_mul _)
    filter_upwards [ae_all_iff.mpr fun v => ae_all_iff.mpr fun hv => hD.ne_zero v hv] with z hz
    rw [one_mul]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ d.D
    · have h2 : height (Graph.Defect.merge d.D h t 0 1 z v) = 0 := hD.zero v hv z
      rw [Steps.weight, h2, decide_eq_false (lt_irrefl _), hs' v hv]
      refine congrArg (lettersValue (S v)) ?_
      simp [stepValue, h2]
    · exact (congrArg (lettersValue (S v)) (stepValue_side m j (hz v hv))).trans (hs v hv _).symm
  rw [← h1]
  cases q
  exacts [(d.letters_tendsto hL m j S).1, (d.letters_tendsto hL m j S).2]

omit hL in
/-- **Functions of the positions of the vertices.** If the functions `W k v` converge for `k → ∞` in
the sense of `LocalLimit`, so do the value and the anomaly of the graph with these functions. -/
theorem graph_limit {W : ℕ → ℕ → Space H T → ℂ} {V : ℕ → Space H T → ℂ}
    (hW : ∀ v, LocalLimit (fun k => W k v) (V v)) (hd : 0 < H+T) {L : ℝ} (hL : 0 < L)
    (d : TestIntegral H T) :
    Tendsto (fun k => q.graph (weightMap (W k))
        (weightDifferential (W k) fun v => spaceSlope (W k v)) L d) atTop
      (𝓝 (q.graph (weightMap V) (weightDifferential V fun v => spaceSlope (V v)) L d)) := by
  have h1 {U : ℕ → Space H T → ℂ} (hU : ∀ v, BoundedDerivs (U v)) :
      weightDifferential U (fun v => spaceSlope (U v)) _ d.form =
        Form.d (posFrame _ H T) (Graph.weightTest d.form fun x => ∏ v : Fin d.size, U v (x v)) := by
    funext x
    exact (d_weightMap (fun v => (hU v).1.differentiable (by simp) _)
      fun I => (d.form_test.1 I).differentiable (by simp) x).symm
  have h2 : LocalLimit (fun k (x : Fin d.size → Space H T) => ∏ v : Fin d.size, W k v (x v))
      fun x => ∏ v : Fin d.size, V v (x v) := .prod _ fun v _ => (hW v).comp_linear
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Space H T) v)
  cases q <;> simp only [graph, TestIntegral.valueWith_eq, TestIntegral.anomalyWith_eq,
    weightMap_eq, h1 fun v => (hW v).last, h1 fun v => (hW v).each _]
  exacts [d.formValue_limit hd hL d.form_test h2, d.formAnomaly_limit hd hL d.form_test h2]

/-- **The letters become numbers** for graphs with all vertices on the wall. The map `A` is the
inclusion of the wall. -/
theorem plane_letters (hd : 0 < h+t) {A : Space h t →L[ℝ] Space (h+0) (t+1)}
    (hA : ∀ x, height (A x) = 0) (d : TestIntegral h t) :
    Tendsto (fun k => q.graph (weightMap fun v x => lettersWeight L j (plateau L j m k) (S v) (A x))
        (weightDifferential (fun v x => lettersWeight L j (plateau L j m k) (S v) (A x))
          fun v => spaceSlope fun x => lettersWeight L j (plateau L j m k) (S v) (A x)) L d) atTop
      (𝓝 ((∏ v : Fin d.size, lettersValue (S v) m) * q.smooth L d)) := by
  have h1 (P : MvPolynomial (Fin (h+0)) ℂ) : LocalLimit
      (fun k (x : Space h t) => letterWeight L j (plateau L j m k) P (A x))
        fun _ => MvPolynomial.constantCoeff P * m := by
    refine (((plateau_limit hL j m).applyJet P).comp_linear A).congr (fun k x => ?_) fun x => ?_
    · rw [letterWeight, hA, show jump L 0 = 0 by simp [jump, halfErf], Complex.ofReal_zero,
        mul_zero, add_zero]
    · rw [applyJet_plateauLimit hL, plateauLimit, hA]
      simp [halfErf]
  have h2 (l : List (MvPolynomial (Fin (h+0)) ℂ)) : LocalLimit
      (fun k (x : Space h t) => lettersWeight L j (plateau L j m k) l (A x))
        fun _ => lettersValue l m := by
    induction l with
    | nil => exact .const (.const 1)
    | cons P l ih =>
      refine ((h1 P).mul ih).congr (fun k x => ?_) fun x => ?_
      · simp only [lettersWeight, List.map_cons, List.prod_cons]
      · simp only [lettersValue, List.map_cons, List.prod_cons]
  have h3 := q.graph_limit (fun v => h2 (S v)) hd hL d
  have h4 : (fun v => spaceSlope fun _ : Space h t => lettersValue (S v) m) = 0 := by
    funext v x i
    simp [spaceSlope]
  rwa [h4, q.graph_const hd hL] at h3

end Letters

end Quantity
end HTProof
end
