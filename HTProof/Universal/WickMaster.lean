module

public import HTProof.Universal.TestIntegral
public import HTProof.Universal.WickIntegral

/-!
# The action and the master equation of a graph as Feynman integrals

Layer U of `SPEC.md`, sections 3.2 and 4.3. No field appears here. The regulated effective action
and the left side of the regulated master equation are sums of the integrals
`TestIntegral.regulated` and `TestIntegral.defect` of connected graphs, with the signs `wickOrder`
and `masterOrder`. With these signs they become the usual Feynman integrals in Wick's order, for a
graph with `n` vertices and at least one edge, a test form `a` and `0 < ε`: the propagators stand
first, in the order of the edges, and then `a`. Let `P_e` be the propagator `P_ε^L` on the edge `e`,
with its holomorphic derivatives.

* `Wick.regulated_edges`: the integral of `P_1 ⋯ P_m a`.
* `Wick.defect_edges`, for `0 < L` and `0 < H + T`: a signed sum of the integrals of
  `P_1 ⋯ K_L ⋯ P_m a`, with the heat kernel `K_L` on one edge, over all edges, and of the integral
  of `P_1 ⋯ P_m da`. The signs come from moving `d` past the propagators in front, as in
  `d(P_1 ⋯ P_m a)`. The factor `(-1)^((H+T)n)` comes from moving an odd operator past the integrals
  over the `n` positions.

By `dP_ε^L = K_L - K_ε` the terms of `defect_edges` are all terms of `∫ d(P_1 ⋯ P_m a) = 0` except
those with `K_ε`. This explains the signs. It is not used in the proof.

All these integrals over the positions converge absolutely (`Wick.integrable_propagators`,
`Wick.integrable_propagatorsHeat`).

For the sums over all pairings see `Fields/FeynmanSums.lean`.
-/

@[expose] public section

namespace HTProof.Wick

open MeasureTheory

variable {n m k H T : ℕ}

/-- The product of the propagators `P_ε^L` of the edges, in their order, with the derivatives of the
word `q`. -/
noncomputable def propagators (G : Graph n m) (q : Fin k → Fin m × Fin H) (ε L : ℝ) :
    Form (Fin n → Space H T) (PosDir n H T) := fun x =>
  (List.ofFn fun e => edgeForm G q e (propagatorInt ε L) x).prod

/-- The same product with the heat kernel `K_L` on the edge `e`. -/
noncomputable def propagatorsHeat (G : Graph n m) (q : Fin k → Fin m × Fin H) (ε L : ℝ)
    (e : Fin m) : Form (Fin n → Space H T) (PosDir n H T) := fun x =>
  (List.ofFn fun j => edgeForm G q j
    (if j = e then fun y => propagatorK (y, L) else propagatorInt ε L) x).prod

/-- The integral of the product of the propagators and a test form converges absolutely. -/
theorem integrable_propagators (G : Graph n m) (hG : G.Connected) {a : TestForm n H T}
    (ha : IsTestData a) (q : Fin k → Fin m × Fin H) {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    Integrable fun x => trace (propagators G q ε L x * a x) :=
  (wickOrder_WD G hG ha q hε L).1

/-- The same with the heat kernel on one edge. -/
theorem integrable_propagatorsHeat (hd : 0 < H + T) (G : Graph n (m + 1)) (hG : G.Connected)
    {a : TestForm n H T} (ha : IsTestData a) (q : Fin k → Fin (m + 1) × Fin H) {ε L : ℝ}
    (hε : 0 < ε) (hL : 0 < L) (e : Fin (m + 1)) :
    Integrable fun x => trace (propagatorsHeat G q ε L e x * a x) :=
  (masterOrder_boxFaceD G hG hd ha q e hε L hL).1

/-- **The regulated action of a graph** is the Feynman integral with the propagators in Wick's
order: first the propagators, in the order of the edges, and then the test form. -/
theorem regulated_edges (G : Graph (n + 1) (m + 1)) (hG : G.Connected) {a : TestForm (n + 1) H T}
    (ha : IsTestData a) (q : Fin k → Fin (m + 1) × Fin H) {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    wickOrder (H + T) (m + 1) * (TestIntegral.edges G hG a ha q).regulated ε L =
      ∫ x, trace (propagators G q ε L x * a x) :=
  (wickOrder_WD G hG ha q hε L).2

theorem masterOrder_eq {d : ℕ} (hd : 0 < d) (m : ℕ) :
    masterOrder d m = -((-1) ^ ((d - 1) * m) * wickOrder d m) := by
  obtain ⟨d, rfl⟩ : ∃ b, d = b + 1 := ⟨d - 1, by omega⟩
  have h : m * (m + 1) / 2 = m * (m - 1) / 2 + m := by
    cases m with
    | zero => rfl
    | succ m =>
      rw [Nat.add_sub_cancel, show (m + 1) * (m + 1 + 1) = (m + 1) * m + (m + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ two_pos]
  rw [masterOrder, wickOrder, h, Nat.add_sub_cancel, ← pow_add,
    neg_one_pow_eq (B := d * m + (d + 1 + 1) * (m * (m - 1) / 2)) m (by ring)]

/-- **The left side of the master equation of a graph.** With the sign `masterOrder` it is a signed
sum of the integrals with the heat kernel on one edge and of the integral with the differentiated
test form. -/
theorem defect_edges (hd : 0 < H + T) (G : Graph (n + 1) (m + 1)) (hG : G.Connected)
    {a : TestForm (n + 1) H T} (ha : IsTestData a) (q : Fin k → Fin (m + 1) × Fin H) {ε L : ℝ}
    (hε : 0 < ε) (hL : 0 < L) :
    masterOrder (H + T) (m + 1) * (TestIntegral.edges G hG a ha q).defect ε L =
      (-1 : ℂ) ^ ((H + T) * (n + 1)) *
        ((∑ e, (-1) ^ ((H + T - 1) * e.val) * ∫ x, trace (propagatorsHeat G q ε L e x * a x)) +
          (-1) ^ ((H + T - 1) * (m + 1)) *
            ∫ x, trace (propagators G q ε L x * Form.d (posFrame (n + 1) H T) a x)) := by
  have h : masterOrder (H + T) (m + 1) * ∑ e, G.boxFaceD a q ε L e L =
      (-1) ^ ((n + 1) * (H + T)) *
        ∑ e, (-1) ^ ((H + T - 1) * e.val) * ∫ x, trace (propagatorsHeat G q ε L e x * a x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => (masterOrder_boxFaceD G hG hd ha q e hε L hL).2
  have h' : wickOrder (H + T) (m + 1) * G.WD (Form.d (posFrame (n + 1) H T) a) q ε L =
      ∫ x, trace (propagators G q ε L x * Form.d (posFrame (n + 1) H T) a x) :=
    (wickOrder_WD G hG ha.d q hε L).2
  rw [TestIntegral.defect, mul_sub, h, masterOrder_eq hd, mul_comm (H + T)]
  linear_combination ((-1) ^ ((n + 1) * (H + T)) * (-1) ^ ((H + T - 1) * (m + 1))) * h'

end HTProof.Wick
