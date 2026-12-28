module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Chains of convolutions

Layer A of `SPEC.md`: no graph and no field appears here.

Let `k a`, `a > 0`, be a semigroup under convolution, for example the heat kernels. For points
`y = x_{-1}, x_0, …, x_{n-1}, x_n = 0` the integral of `∏ i, k (s i) (x_{i-1} - x_i)` over
`x_0, …, x_{n-1}` is `k (∑ i, s i) y` (`lintegral_chain`). In particular the integral over a closed
chain through the origin is `k (∑ i, s i) 0` (`lintegral_closed_chain`). Gaussians are a semigroup
because the sum of two squares can be completed to one square in the variable of integration
(`norm_sub_sq_div_add`).
-/

@[expose] public section

namespace HTProof

open MeasureTheory
open scoped ENNReal

/-- **Completing the square**: the exponent of the product of two Gaussians in `x`. -/
theorem norm_sub_sq_div_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (x y : E) :
    ‖y - x‖ ^ 2 / a + ‖x‖ ^ 2 / b =
      ‖x - (b / (a + b)) • y‖ ^ 2 / (a * b / (a + b)) + ‖y‖ ^ 2 / (a + b) := by
  have h : a + b ≠ 0 := (add_pos ha hb).ne'
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm y x,
    mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

variable {V : Type*} [AddCommGroup V] [MeasureSpace V] [MeasurableSub₂ V]
  [SigmaFinite (volume : Measure V)] {k : ℝ → V → ℝ≥0∞} (hk : ∀ a, Measurable (k a))
  (h : ∀ a b, 0 < a → 0 < b → ∀ y, ∫⁻ x, k a (y - x) * k b x = k (a + b) y)

include hk h

/-- **The integral over a chain.** If the convolution of `k a` and `k b` is `k (a + b)`, the
integral of the product of the `k (s i)` at the differences of successive points of a chain from
`y` to the origin is `k (∑ i, s i) y`. -/
theorem lintegral_chain {n : ℕ} {s : Fin (n + 1) → ℝ} (hs : ∀ i, 0 < s i) (y : V) :
    ∫⁻ x : Fin n → V, ∏ i, k (s i) ((Fin.cons y x : Fin (n + 1) → V) i -
      (Fin.snoc x 0 : Fin (n + 1) → V) i) = k (∑ i, s i) y := by
  induction n generalizing y with
  | zero =>
    have hx (x : Fin 0 → V) : (Fin.snoc x 0 : Fin 1 → V) 0 = 0 := rfl
    simp [volume_pi, hx]
  | succ n ih =>
    -- `p.1` is the point next to `y`, and `p.2` is the rest of the chain
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => V) 0
    have he : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove _ 0
    let f (p : V × (Fin n → V)) : ℝ≥0∞ := ∏ i, k (s i.succ)
      ((Fin.cons p.1 p.2 : Fin (n + 1) → V) i - (Fin.snoc p.2 0 : Fin (n + 1) → V) i)
    have hx (x : Fin (n + 1) → V) : ∏ i, k (s i) ((Fin.cons y x : Fin (n + 2) → V) i -
        (Fin.snoc x 0 : Fin (n + 2) → V) i) = k (s 0) (y - (e x).1) * f (e x) := by
      rw [← Fin.cons_self_tail x, Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
      rfl
    have hf : Measurable f := by
      refine Finset.measurable_prod _ fun i _ => (hk _).comp (Measurable.sub ?_ ?_)
      · refine Fin.cases measurable_fst (fun j => ?_) i
        exact (measurable_pi_apply j).comp measurable_snd
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp only [Fin.snoc_castSucc]
          exact (measurable_pi_apply j).comp measurable_snd
    have hf' : Measurable fun p : V × (Fin n → V) => k (s 0) (y - p.1) * f p :=
      ((hk _).comp (measurable_const.sub measurable_fst)).mul hf
    have hi (x₀ : V) : ∫⁻ x, k (s 0) (y - x₀) * f (x₀, x) =
        k (s 0) (y - x₀) * k (∑ i : Fin (n + 1), s i.succ) x₀ :=
      (lintegral_const_mul _ (hf.comp measurable_prodMk_left)).trans
        (congrArg _ (ih (fun i => hs i.succ) x₀))
    simp only [hx]
    rw [he.lintegral_comp hf', lintegral_prod _ hf'.aemeasurable]
    simp only [hi]
    rw [h _ _ (hs 0) (Finset.sum_pos (fun i _ => hs _) Finset.univ_nonempty), Fin.sum_univ_succ s]

/-- **The integral over a closed chain** through the origin, with the points `x_0, …, x_{n-1}` and
`x_n = 0`, the differences `x_e - x_{e+1}` and the last difference `x_n - x_0`. -/
theorem lintegral_closed_chain {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : ∀ e, 0 < t e) :
    ∫⁻ x : Fin n → V, ∏ e, k (t e) ((Fin.snoc x 0 : Fin (n + 1) → V) e -
      (Fin.snoc x 0 : Fin (n + 1) → V) (finRotate (n + 1) e)) = k (∑ e, t e) 0 := by
  rw [← Equiv.sum_comp (finRotate (n + 1)).symm t, ← lintegral_chain hk h (fun _ => ht _) 0]
  refine lintegral_congr fun x => ?_
  refine (Finset.prod_congr rfl fun e _ => ?_).trans (Equiv.prod_comp (finRotate (n + 1)) _)
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun y => k (t e) (y - _)) (congrFun (Fin.snoc_eq_cons_rotate x 0) e)

end HTProof
