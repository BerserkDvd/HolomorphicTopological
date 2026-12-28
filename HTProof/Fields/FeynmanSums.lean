module

public import HTProof.Fields.WickAction
public import HTProof.Universal.WickMaster

/-!
# The regulated sums as sums of Feynman integrals

Layer D of `SPEC.md`, section 4.3. The regulated action and the left side of the regulated master
equation are defined by integrals over boxes of Schwinger times, with the signs `wickOrder` and
`masterOrder`. These are the sums in `Bulk.OffShell.limits` and `Bulk.Heat`. Here they are written
as sums over the connected pairings of the Feynman integrals `Wick.feynman` and
`Wick.feynmanDefect`. In this form the signs `wickOrder` and `masterOrder` do not appear
(`Wick.regulated_sum`, `Wick.defect_sum`).

For a graph with edges the integrals over the positions converge absolutely
(`Wick.integrable_propagators`, `Wick.integrable_propagatorsHeat`). It is not proved that the second
sum is `QW + ħΔW + ½{W,W}` for the functional `W` given by the first sum.
-/

@[expose] public section
noncomputable section

namespace HTProof.Wick

open MeasureTheory IntegralSum TestIntegral MvPolynomial
open Pairing Operator PairingData
open scoped Classical

variable {H T : ℕ}

/-- The Feynman integral of a term: the integral over the positions of the propagators `P_ε^L` of
the edges, with their derivatives, times the test form. -/
def feynman (ε L : ℝ) : TestIntegral H T → ℂ
  | vertex a _ => ∫ x, trace (a x)
  | edges G _ a _ q => ∫ x, trace (propagators G q ε L x * a x)

/-- The signed sum of the integrals with the heat kernel `K_L` on one edge and of the integral with
the differentiated test form. The signs are those of `d(P_1 ⋯ P_m a)`, times `(-1)^((H+T)n)` for `n`
vertices. -/
def feynmanDefect (ε L : ℝ) : TestIntegral H T → ℂ
  | vertex a _ => (-1 : ℂ) ^ (H + T) * ∫ x, trace (Form.d (posFrame 1 H T) a x)
  | @edges _ _ n m _ G _ a _ q => (-1 : ℂ) ^ ((H + T) * (n + 1)) *
      ((∑ e, (-1) ^ ((H + T - 1) * e.val) * ∫ x, trace (propagatorsHeat G q ε L e x * a x)) +
        (-1) ^ ((H + T - 1) * (m + 1)) *
          ∫ x, trace (propagators G q ε L x * Form.d (posFrame (n + 1) H T) a x))

theorem vertexIntegral_trace (a : TestForm 1 H T) : vertexIntegral a = ∫ x, trace (a x) :=
  integral_congr_ae (.of_forall fun x => by
    simpa [vertexDensity] using coeff_fibreMap_time (m := 0) (a x))

variable {f g : TestIntegral H T → ℂ} {s : ℕ → ℂ}
  (hfg : ∀ {n m k : ℕ} (G : Graph (n + 1) (m + 1)) (hG : G.Connected) (a : TestForm (n + 1) H T)
    (ha : IsTestData a) (q : Fin k → Fin (m + 1) × Fin H),
    s (m + 1) * f (edges G hG a ha q) = g (edges G hG a ha q))
include hfg

theorem edgePolynomial_value {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ]
    [Fintype J] {odd : ι → Bool} (φ : TestField odd H T σ J) {k n m : ℕ} (a : Fin k → ι)
    (w : Fin k → Fin (n + 1)) (r : R) (K : Graph (n + 1) m) (hg : K.Connected) (hk : 0 < k)
    (P : EdgeJets m (Fin k) H) : s m • value f (φ.edgePolynomial a w K r hk hg P) =
      value g (φ.edgePolynomial a w K r hk hg P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add, map_add, map_add, smul_add, hp, hq]
  | monomial p c =>
    rw [TestField.edgePolynomial_monomial, map_smul, map_smul, smul_comm]
    refine congrArg _ ?_
    cases m with
    | zero => simp [TestField.edgeWord]
    | succ m =>
      simp only [TestField.edgeWord, map_sum, value_single, Finset.smul_sum, smul_smul, hfg]

variable {ι J σ R β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  [Fintype β] (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R) (X : β → JetWord ι H)
  (v : β → ℕ) (c : β → R) (b : ℕ)

/-- If `s m` times the value `f` of every graph with `m` edges is its value `g`, then the sum with
the weights `s m` has the same value for `f` as the sum without weights has for `g`. -/
theorem weightedExpansion_value (h0 : ∀ a ha, s 0 * f (vertex a ha) = g (vertex a ha)) :
    value f (G.weightedExpansion φ h X v c s b) = value g (G.expansion φ h X v c b) := by
  have hv : s 0 • value f (∑ i, φ.vertexTerm (c i) (X i)) =
      value g (∑ i, φ.vertexTerm (c i) (X i)) := by
    simp only [TestField.vertexTerm, TestField.vertexWord, map_sum, map_smul, value_single,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [← h0, smul_comm (s 0), smul_smul (s 0)]
  have ht (k : ℕ) (e : Fin (k + 2) → β) (p) :
      value f (s p.val.card • G.connectedTerm φ h (X ∘ e) (v ∘ e) (c ∘ e) p) =
        value g (G.connectedTerm φ h (X ∘ e) (v ∘ e) (c ∘ e) p) := by
    rw [map_smul]
    unfold connectedTerm
    split
    · rw [map_smul, map_smul, smul_comm]
      exact congrArg _ (edgePolynomial_value hfg φ _ _ _ _ _ _ _)
    · rw [map_zero, map_zero, smul_zero]
  rw [weightedExpansion, expansion, map_add, map_add, map_smul, hv, connectedExpansion,
    map_sum (value f) _ (Finset.range _), map_sum (value g) _ (Finset.range _)]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [connectedOrder, map_smul, map_smul, map_sum, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ => ht k e p

omit hfg

/-- **The regulated action** is the sum over the connected pairings of the Feynman integrals, with
the propagators `P_ε^L` in front of the remaining fields. -/
theorem regulated_sum {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    value (regulated ε L) (G.weightedExpansion φ h X v c (wickOrder (H + T)) b) =
      value (feynman ε L) (G.expansion φ h X v c b) :=
  weightedExpansion_value (fun G hG _ ha q => regulated_edges G hG ha q hε L) G φ h X v c b
    fun a _ => by rw [wickOrder_zero, one_mul]; exact vertexIntegral_trace a

/-- **The left side of the regulated master equation** is the sum over the connected pairings of
the integrals with the heat kernel on one edge and of those with the differentiated fields. -/
theorem defect_sum (hd : 0 < H + T) {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    value (defect ε L) (G.weightedExpansion φ h X v c (masterOrder (H + T)) b) =
      value (feynmanDefect ε L) (G.expansion φ h X v c b) :=
  weightedExpansion_value (fun G hG _ ha q => defect_edges hd G hG ha q hε hL) G φ h X v c b
    fun a _ => by
      change _ * -(_ * vertexIntegral _) = _ * ∫ x, _
      rw [← vertexIntegral_trace]
      simp [masterOrder]

end HTProof.Wick
end
