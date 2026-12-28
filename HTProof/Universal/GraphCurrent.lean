module

public import HTProof.Universal.GraphFlow
public import HTProof.Universal.GraphGauss

/-!
# Currents integrated against a test function

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(a,b). No field appears here.

Let `f` be a function of the positions, in place of the plane wave, and let `Ψ` be a weight:
a function which the holomorphic derivative at each vertex `v` multiplies by minus twice the
net current `∑_e ± y_e^a` out of `v`. The Gaussian weight of the graph times a product of
functions `y` and `s` along edges is such a weight (`Graph.isWeight_ysProd`).

* `Graph.IsWeight.integral_shiftFun`: the net current out of a vertex, integrated against `f`,
  is the integral of the Wirtinger derivative of `f` at that vertex. This is an integration by
  parts.
* `Graph.IsWeight.norm_integral_yCoord_le`: hence the current along each edge, integrated
  against `f`, is at most four times the sum over the vertices of the moduli of the integrals
  of the Wirtinger derivatives of `f`. The bound does not depend on the Schwinger times.

The graph need not be connected. What is asked of `f` is `Graph.Tame`: with its first
derivative, and times the Gaussian of the graph, it has a Gaussian bound in all the positions.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The Wirtinger derivative `∂/∂x_v^a` of a function of the positions. -/
noncomputable def wirt (v : Fin n) (a : Fin H) (f : (Fin n → Space H T) → ℂ)
    (x : Fin n → Space H T) : ℂ :=
  (fderiv ℝ f x (Pi.single v (Pi.single a 1, 0))
    + I * fderiv ℝ f x (Pi.single v (Pi.single a (-I), 0))) / 2

/-- A function of the positions which, with its first derivative and times the Gaussian of the
graph at the Schwinger times `t`, has a Gaussian bound in all the positions. -/
def Graph.Tame (G : Graph (n + 1) m) (t : Fin m → ℝ) (f : (Fin n → Space H T) → ℂ) : Prop :=
  Differentiable ℝ f ∧ ∃ B c C : ℝ, 0 < c ∧ ∀ x,
    (‖f x‖ + ‖fderiv ℝ f x‖) * Real.exp (-G.quad x t) ≤ C * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)

/-- A function bounded by a tame function, a polynomial and the Gaussian of the graph is
integrable. -/
theorem Graph.Tame.integrable {G : Graph (n + 1) m} {t : Fin m → ℝ}
    {f : (Fin n → Space H T) → ℂ} (hf : G.Tame t f) {h : (Fin n → Space H T) → ℂ}
    (hm : AEStronglyMeasurable h volume) (C : ℝ) (k : ℕ)
    (hb : ∀ x, ‖h x‖ ≤ (‖f x‖ + ‖fderiv ℝ f x‖)
      * (C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t))) : Integrable h volume := by
  obtain ⟨-, B, c, Cf, hc, hfb⟩ := hf
  refine ((integrable_exp_norm volume (B + k) hc).const_mul (|C| * Cf)).mono' hm
    (Filter.Eventually.of_forall fun x => ?_)
  have hpow : (1 + ‖x‖) ^ k ≤ Real.exp (k * ‖x‖) := one_add_norm_pow_le_exp x k
  have hnn : 0 ≤ ‖f x‖ + ‖fderiv ℝ f x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hCk : C * (1 + ‖x‖) ^ k ≤ |C| * Real.exp (k * ‖x‖) :=
    mul_le_mul (le_abs_self C) hpow (pow_nonneg (by positivity) k) (abs_nonneg C)
  calc ‖h x‖ ≤ (‖f x‖ + ‖fderiv ℝ f x‖) * (C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t)) := hb x
    _ ≤ (‖f x‖ + ‖fderiv ℝ f x‖) * (|C| * Real.exp (k * ‖x‖) * Real.exp (-G.quad x t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hCk (Real.exp_pos _).le) hnn
    _ = |C| * Real.exp (k * ‖x‖) * ((‖f x‖ + ‖fderiv ℝ f x‖) * Real.exp (-G.quad x t)) := by
        ring
    _ ≤ |C| * Real.exp (k * ‖x‖) * (Cf * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hfb x)
          (mul_nonneg (abs_nonneg C) (Real.exp_pos _).le)
    _ = |C| * Cf * Real.exp ((B + k) * ‖x‖ - c * ‖x‖ ^ 2) := by
        have he : Real.exp (k * ‖x‖) * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)
            = Real.exp ((B + k) * ‖x‖ - c * ‖x‖ ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← he]
        ring

/-- **A weight** at the Schwinger times `t`, for the holomorphic direction `a`: a function
which is differentiable above `t`, which the holomorphic derivative at each vertex `v`
multiplies by minus twice the net current `∑_e ± y_e^a` out of `v`, and which, with its
derivative, is bounded by a polynomial times the Gaussian of the graph. -/
structure Graph.IsWeight (G : Graph (n + 1) m) (t : Fin m → ℝ) (a : Fin H)
    (Ψ : GraphSpace n m H T → ℂ) : Prop where
  diff : ∀ x, DifferentiableAt ℝ Ψ (x, t)
  hol : ∀ (v : Fin n) (j : GraphDir n m H T) (x : Fin n → Space H T),
    (holFrame v a).deriv j Ψ (x, t) = -2 * G.shiftFun v a (x, t) * Ψ (x, t)
  bound : ∃ (C : ℝ) (k : ℕ), ∀ x,
    ‖Ψ (x, t)‖ ≤ C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t)
      ∧ ‖fderiv ℝ Ψ (x, t)‖ ≤ C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t)

namespace Graph.IsWeight

variable {G : Graph (n + 1) m} {t : Fin m → ℝ} {a : Fin H} {Ψ : GraphSpace n m H T → ℂ}
  {f : (Fin n → Space H T) → ℂ}

theorem hasFDerivAt_slice (hΨ : G.IsWeight t a Ψ) (x : Fin n → Space H T) :
    HasFDerivAt (fun x' : Fin n → Space H T => Ψ (x', t))
      ((fderiv ℝ Ψ (x, t)).comp (ContinuousLinearMap.inl ℝ (Fin n → Space H T) (Fin m → ℝ)))
      x :=
  ((hΨ.diff x).hasFDerivAt).comp x (hasFDerivAt_prodMk_left x t)

theorem fderiv_slice (hΨ : G.IsWeight t a Ψ) (x w : Fin n → Space H T) :
    fderiv ℝ (fun x' : Fin n → Space H T => Ψ (x', t)) x w = fderiv ℝ Ψ (x, t) (w, 0) := by
  rw [(hΨ.hasFDerivAt_slice x).fderiv]
  rfl

theorem continuous_slice (hΨ : G.IsWeight t a Ψ) :
    Continuous fun x : Fin n → Space H T => Ψ (x, t) :=
  continuous_iff_continuousAt.mpr fun x => (hΨ.hasFDerivAt_slice x).continuousAt

theorem norm_fderiv_slice_le (hΨ : G.IsWeight t a Ψ) (x w : Fin n → Space H T) :
    ‖fderiv ℝ (fun x' : Fin n → Space H T => Ψ (x', t)) x w‖ ≤ ‖fderiv ℝ Ψ (x, t)‖ * ‖w‖ := by
  rw [hΨ.fderiv_slice]
  refine ((fderiv ℝ Ψ (x, t)).le_opNorm _).trans (le_of_eq ?_)
  congr 1
  simp [Prod.norm_def]

/-- The product of `f` and the weight is integrable. -/
theorem integrable_mul (hΨ : G.IsWeight t a Ψ) (hf : G.Tame t f) :
    Integrable (fun x : Fin n → Space H T => f x * Ψ (x, t)) volume := by
  obtain ⟨C, k, hC⟩ := hΨ.bound
  refine hf.integrable (hf.1.continuous.mul hΨ.continuous_slice).aestronglyMeasurable C k
    fun x => ?_
  rw [norm_mul]
  exact mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) (hC x).1 (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The product of `f` and a derivative of the weight is integrable. -/
theorem integrable_mul_fderiv (hΨ : G.IsWeight t a Ψ) (hf : G.Tame t f)
    (w : Fin n → Space H T) :
    Integrable (fun x : Fin n → Space H T =>
      f x * fderiv ℝ (fun x' : Fin n → Space H T => Ψ (x', t)) x w) volume := by
  obtain ⟨C, k, hC⟩ := hΨ.bound
  refine hf.integrable (hf.1.continuous.aestronglyMeasurable.mul
    (measurable_fderiv_apply_const ℝ _ w).aestronglyMeasurable) (C * ‖w‖) k fun x => ?_
  have hCx : 0 ≤ C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t) :=
    (norm_nonneg _).trans (hC x).1
  rw [norm_mul]
  calc ‖f x‖ * ‖fderiv ℝ (fun x' : Fin n → Space H T => Ψ (x', t)) x w‖
      ≤ (‖f x‖ + ‖fderiv ℝ f x‖) * (‖fderiv ℝ Ψ (x, t)‖ * ‖w‖) :=
        mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) (hΨ.norm_fderiv_slice_le x w)
          (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (‖f x‖ + ‖fderiv ℝ f x‖)
        * (C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t) * ‖w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC x).2 (norm_nonneg _))
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖f x‖ + ‖fderiv ℝ f x‖) * (C * ‖w‖ * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t)) := by
        ring

/-- The product of a derivative of `f` and the weight is integrable. -/
theorem integrable_fderiv_mul (hΨ : G.IsWeight t a Ψ) (hf : G.Tame t f)
    (w : Fin n → Space H T) :
    Integrable (fun x : Fin n → Space H T => fderiv ℝ f x w * Ψ (x, t)) volume := by
  obtain ⟨C, k, hC⟩ := hΨ.bound
  refine hf.integrable ((measurable_fderiv_apply_const ℝ f w).aestronglyMeasurable.mul
    hΨ.continuous_slice.aestronglyMeasurable) (C * ‖w‖) k fun x => ?_
  have hCx : 0 ≤ C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t) :=
    (norm_nonneg _).trans (hC x).1
  rw [norm_mul]
  calc ‖fderiv ℝ f x w‖ * ‖Ψ (x, t)‖
      ≤ (‖fderiv ℝ f x‖ * ‖w‖) * (C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t)) :=
        mul_le_mul ((fderiv ℝ f x).le_opNorm w) (hC x).1 (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ((‖f x‖ + ‖fderiv ℝ f x‖) * ‖w‖) * (C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
          hCx
    _ = (‖f x‖ + ‖fderiv ℝ f x‖) * (C * ‖w‖ * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t)) := by
        ring

/-- The product of `f`, an antiholomorphic coordinate of a vertex and the weight is
integrable. -/
theorem integrable_mul_bar (hΨ : G.IsWeight t a Ψ) (hf : G.Tame t f) (w : Fin (n + 1)) :
    Integrable (fun x : Fin n → Space H T =>
      f x * ((starRingEnd ℂ) ((anchorPos n H T x w).1 a) * Ψ (x, t))) volume := by
  obtain ⟨C, k, hC⟩ := hΨ.bound
  have hcoord : Continuous fun x : Fin n → Space H T =>
      (starRingEnd ℂ) ((anchorPos n H T x w).1 a) :=
    Complex.continuous_conj.comp ((continuous_apply a).comp (continuous_fst.comp
      ((continuous_apply w).comp (anchorPos n H T).continuous)))
  refine hf.integrable (hf.1.continuous.mul (hcoord.mul hΨ.continuous_slice)).aestronglyMeasurable
    C (k + 1) fun x => ?_
  have hCx : 0 ≤ C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t) :=
    (norm_nonneg _).trans (hC x).1
  have hbar : ‖(starRingEnd ℂ) ((anchorPos n H T x w).1 a)‖ ≤ 1 + ‖x‖ := by
    rw [RCLike.norm_conj]
    refine Fin.lastCases ?_ (fun v => ?_) w
    · rw [anchorPos_last]
      simpa using add_nonneg zero_le_one (norm_nonneg x)
    · rw [anchorPos_castSucc]
      have h1 : ‖(x v).1 a‖ ≤ ‖x‖ :=
        ((norm_le_pi_norm (x v).1 a).trans (norm_fst_le (x v))).trans (norm_le_pi_norm x v)
      linarith
  rw [norm_mul, norm_mul]
  calc ‖f x‖ * (‖(starRingEnd ℂ) ((anchorPos n H T x w).1 a)‖ * ‖Ψ (x, t)‖)
      ≤ (‖f x‖ + ‖fderiv ℝ f x‖)
        * ((1 + ‖x‖) * (C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t))) :=
        mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
          (mul_le_mul hbar (hC x).1 (norm_nonneg _) (by positivity))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖f x‖ + ‖fderiv ℝ f x‖) * (C * (1 + ‖x‖) ^ (k + 1) * Real.exp (-G.quad x t)) := by
        ring

/-- The product of `f`, the function `y` along an edge and the weight is integrable. -/
theorem integrable_mul_yCoord (hΨ : G.IsWeight t a Ψ) (hf : G.Tame t f) (e : Fin m) :
    Integrable (fun x : Fin n → Space H T =>
      f x * (yCoord a (G.anchoredEdgeMap e (x, t)) * Ψ (x, t))) volume := by
  have h := ((hΨ.integrable_mul_bar hf (G.src e)).sub
    (hΨ.integrable_mul_bar hf (G.tgt e))).div_const (t e : ℂ)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  rw [G.yCoord_anchored_eq_sub]
  ring

/-- **The net current out of a vertex, integrated against `f`.** It is the integral of the
Wirtinger derivative of `f` at the vertex against the weight. -/
theorem integral_shiftFun (hΨ : G.IsWeight t a Ψ) (hf : G.Tame t f) (v : Fin n) :
    ∫ x : Fin n → Space H T, f x * (G.shiftFun v a (x, t) * Ψ (x, t))
      = ∫ x : Fin n → Space H T, wirt v a f x * Ψ (x, t) := by
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : Fin n → Space H T, w₁ = Pi.single v (Pi.single a 1, 0) := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w₂ : Fin n → Space H T, w₂ = Pi.single v (Pi.single a (-I), 0) :=
    ⟨_, rfl⟩
  obtain ⟨Ψt, hΨt⟩ : ∃ Ψt : (Fin n → Space H T) → ℂ, Ψt = fun x => Ψ (x, t) := ⟨_, rfl⟩
  have ibp : ∀ w : Fin n → Space H T,
      ∫ x, f x * fderiv ℝ Ψt x w = -∫ x, fderiv ℝ f x w * Ψt x := by
    intro w
    rw [hΨt]
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hΨ.integrable_fderiv_mul hf w) (hΨ.integrable_mul_fderiv hf w) (hΨ.integrable_mul hf)
      (fun x _ => hf.1.differentiableAt) (fun x _ => (hΨ.hasFDerivAt_slice x).differentiableAt)
  have hD : ∀ x : Fin n → Space H T, fderiv ℝ Ψt x w₁ + I * fderiv ℝ Ψt x w₂
      = -2 * G.shiftFun v a (x, t) * Ψ (x, t) := by
    intro x
    rw [hΨt, hΨ.fderiv_slice, hΨ.fderiv_slice, hw₁, hw₂]
    exact hΨ.hol v (GraphDir.pos v (Sum.inlₗ a)) x
  have hI1 : ∀ w, Integrable (fun x => f x * fderiv ℝ Ψt x w) volume := fun w => by
    rw [hΨt]
    exact hΨ.integrable_mul_fderiv hf w
  have hI2 : ∀ w, Integrable (fun x => fderiv ℝ f x w * Ψt x) volume := fun w => by
    rw [hΨt]
    exact hΨ.integrable_fderiv_mul hf w
  have e1 : ∫ x : Fin n → Space H T, f x * (G.shiftFun v a (x, t) * Ψ (x, t))
      = (-(1 / 2) : ℂ) * ((∫ x, f x * fderiv ℝ Ψt x w₁) + I * ∫ x, f x * fderiv ℝ Ψt x w₂) := by
    rw [← integral_const_mul I, ← integral_add (hI1 w₁) ((hI1 w₂).const_mul I),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    linear_combination (1 / 2 * f x) * hD x
  have e2 : ∫ x : Fin n → Space H T, wirt v a f x * Ψ (x, t)
      = (1 / 2 : ℂ) * ((∫ x, fderiv ℝ f x w₁ * Ψt x) + I * ∫ x, fderiv ℝ f x w₂ * Ψt x) := by
    rw [← integral_const_mul I, ← integral_add (hI2 w₁) ((hI2 w₂).const_mul I),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [wirt, hΨt, ← hw₁, ← hw₂]
    ring
  rw [e1, e2, ibp w₁, ibp w₂]
  ring

/-- **The current along an edge, integrated against `f`, is bounded by the integrals of the
Wirtinger derivatives of `f`**, uniformly in the Schwinger times. -/
theorem norm_integral_yCoord_le (hΨ : G.IsWeight t a Ψ) (hf : G.Tame t f)
    (ht : ∀ e, 0 < t e) (e : Fin m) :
    ‖∫ x : Fin n → Space H T, f x * (yCoord a (G.anchoredEdgeMap e (x, t)) * Ψ (x, t))‖
      ≤ 4 * ∑ v, ‖∫ x : Fin n → Space H T, wirt v a f x * Ψ (x, t)‖ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin (n + 1) → ℂ, φ = fun w =>
      ∫ x : Fin n → Space H T, f x * ((starRingEnd ℂ) ((anchorPos n H T x w).1 a) * Ψ (x, t)) :=
    ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Fin m → ℂ, J = fun e' =>
      ∫ x : Fin n → Space H T, f x * (yCoord a (G.anchoredEdgeMap e' (x, t)) * Ψ (x, t)) :=
    ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℂ, d = fun v =>
      ∫ x : Fin n → Space H T, wirt v a f x * Ψ (x, t) := ⟨_, rfl⟩
  have hJφ : ∀ e', (φ (G.src e') - φ (G.tgt e')) / (t e' : ℂ) = J e' := by
    intro e'
    rw [hφ, hJ]
    simp only
    rw [← integral_sub (hΨ.integrable_mul_bar hf _) (hΨ.integrable_mul_bar hf _),
      ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [G.yCoord_anchored_eq_sub]
    ring
  have hdiv : ∀ v : Fin n, ∑ e', (G.incidence e' v : ℂ) * J e' = d v := by
    intro v
    rw [hd, hJ]
    simp only
    rw [← hΨ.integral_shiftFun hf v]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun e' _ => (hΨ.integrable_mul_yCoord hf e').const_mul _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Graph.shiftFun, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    ring
  have hlast : ∑ e', (G.incidenceLast e' : ℂ) * J e' = -∑ v, d v := by
    have h : ∀ e', (G.incidenceLast e' : ℂ) = -∑ v, (G.incidence e' v : ℂ) := fun e' => by
      have h' := G.incidenceLast_add_sum e'
      have h'' : (G.incidenceLast e' : ℂ) + ∑ v, (G.incidence e' v : ℂ) = 0 := by
        exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) h'
      linear_combination h''
    calc ∑ e', (G.incidenceLast e' : ℂ) * J e'
        = -∑ e', ∑ v, (G.incidence e' v : ℂ) * J e' := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e' _ => ?_
          rw [h e', neg_mul, Finset.sum_mul]
      _ = -∑ v, ∑ e', (G.incidence e' v : ℂ) * J e' := by rw [Finset.sum_comm]
      _ = -∑ v, d v := by simp only [hdiv]
  have hflow := G.norm_potential_flow_le ht φ e
  simp only [hJφ] at hflow
  rw [Fin.sum_univ_castSucc] at hflow
  have h1 : ∀ v : Fin n, ∑ e', ((((if G.src e' = Fin.castSucc v then (1 : ℝ) else 0)
      - (if G.tgt e' = Fin.castSucc v then 1 else 0) : ℝ)) : ℂ) * J e' = d v := hdiv
  have h2 : ∑ e', ((((if G.src e' = Fin.last n then (1 : ℝ) else 0)
      - (if G.tgt e' = Fin.last n then 1 else 0) : ℝ)) : ℂ) * J e' = -∑ v, d v := hlast
  simp only [h1, h2] at hflow
  have h3 : ‖-∑ v, d v‖ ≤ ∑ v, ‖d v‖ := by
    rw [norm_neg]
    exact norm_sum_le _ _
  have hJe : J e
      = ∫ x : Fin n → Space H T, f x * (yCoord a (G.anchoredEdgeMap e (x, t)) * Ψ (x, t)) := by
    rw [hJ]
  have hdv : ∀ v, ‖d v‖ = ‖∫ x : Fin n → Space H T, wirt v a f x * Ψ (x, t)‖ := fun v => by
    rw [hd]
  rw [← hJe]
  simp only [← hdv]
  linarith

end Graph.IsWeight

/-- The derivative along a direction of a frame of a finite product of functions, each of
which it annihilates, vanishes. -/
theorem Frame.deriv_finset_prod_eq_zero {E J κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Frame E J) (j : J) (s : Finset κ) (g : κ → E → ℂ) {x : E}
    (hd : ∀ s' : Finset κ, DifferentiableAt ℝ (fun y => ∏ k ∈ s', g k y) x)
    (hd1 : ∀ k, DifferentiableAt ℝ (g k) x) (h0 : ∀ k ∈ s, F.deriv j (g k) x = 0) :
    F.deriv j (fun y => ∏ k ∈ s, g k y) x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact F.deriv_const j 1 x
  | insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    rw [F.deriv_mul j (hd1 k) (hd s), h0 k (Finset.mem_insert_self k s),
      ih fun k' hk' => h0 k' (Finset.mem_insert_of_mem hk'), zero_mul, mul_zero, add_zero]

/-- A product of functions `y` and `s` along edges. -/
noncomputable def Graph.ysProd {κ : Type*} (G : Graph (n + 1) m) (S : Finset κ)
    (fy : κ → Fin m × Fin H) (R : Finset (Fin m × Fin T)) (p : GraphSpace n m H T) : ℂ :=
  (∏ i ∈ S, yCoord (fy i).2 (G.anchoredEdgeMap (fy i).1 p))
    * ∏ j ∈ R, sCoord j.2 (G.anchoredEdgeMap j.1 p)

theorem Graph.poly1_ysProd {κ : Type*} (G : Graph (n + 1) m) (S : Finset κ)
    (fy : κ → Fin m × Fin H) (R : Finset (Fin m × Fin T)) :
    Poly1 (posTimes m) (G.ysProd (H := H) (T := T) S fy R) :=
  (Poly1.finset_prod S (fun i p => yCoord (fy i).2 (G.anchoredEdgeMap (fy i).1 p))
      fun i _ => (poly2_yCoord (G.anchoredEdgeMap (fy i).1) (fy i).1 (fun _ => rfl)
        (fy i).2).1).mul
    (Poly1.finset_prod R (fun j p => sCoord j.2 (G.anchoredEdgeMap j.1 p))
      fun j _ => (poly2_sCoord (G.anchoredEdgeMap j.1) j.1 (fun _ => rfl) j.2).1)

/-- The holomorphic derivative at a vertex of a product of functions `y` and `s` vanishes. -/
theorem Graph.holDeriv_ysProd {κ : Type*} (G : Graph (n + 1) m) (S : Finset κ)
    (fy : κ → Fin m × Fin H) (R : Finset (Fin m × Fin T)) (v : Fin n) (a : Fin H)
    (j : GraphDir n m H T) {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    (holFrame v a).deriv j (G.ysProd S fy R) p = 0 := by
  have hy : ∀ i, Poly1 (posTimes m) (fun p' : GraphSpace n m H T =>
      yCoord (fy i).2 (G.anchoredEdgeMap (fy i).1 p')) := fun i =>
    (poly2_yCoord (G.anchoredEdgeMap (fy i).1) (fy i).1 (fun _ => rfl) (fy i).2).1
  have hs : ∀ j' : Fin m × Fin T, Poly1 (posTimes m) (fun p' : GraphSpace n m H T =>
      sCoord j'.2 (G.anchoredEdgeMap j'.1 p')) := fun j' =>
    (poly2_sCoord (G.anchoredEdgeMap j'.1) j'.1 (fun _ => rfl) j'.2).1
  have h1 : (holFrame v a).deriv j (fun p' : GraphSpace n m H T =>
      ∏ i ∈ S, yCoord (fy i).2 (G.anchoredEdgeMap (fy i).1 p')) p = 0 :=
    Frame.deriv_finset_prod_eq_zero _ j S _
      (fun s' => (Poly1.finset_prod s' _ fun i _ => hy i).1 p.1 p.2 hp)
      (fun i => (hy i).1 p.1 p.2 hp)
      fun i _ => G.holDeriv_yCoord (fy i).1 v a (fy i).2 j (hp (fy i).1)
  have h2 : (holFrame v a).deriv j (fun p' : GraphSpace n m H T =>
      ∏ j' ∈ R, sCoord j'.2 (G.anchoredEdgeMap j'.1 p')) p = 0 :=
    Frame.deriv_finset_prod_eq_zero _ j R _
      (fun s' => (Poly1.finset_prod s' _ fun j' _ => hs j').1 p.1 p.2 hp)
      (fun j' => (hs j').1 p.1 p.2 hp)
      fun j' _ => G.holDeriv_sCoord j'.1 v a j'.2 j (hp j'.1)
  change (holFrame v a).deriv j (fun p' : GraphSpace n m H T =>
    (∏ i ∈ S, yCoord (fy i).2 (G.anchoredEdgeMap (fy i).1 p'))
      * ∏ j' ∈ R, sCoord j'.2 (G.anchoredEdgeMap j'.1 p')) p = 0
  rw [Frame.deriv_mul _ _ ((Poly1.finset_prod S _ fun i _ => hy i).1 p.1 p.2 hp)
    ((Poly1.finset_prod R _ fun j' _ => hs j').1 p.1 p.2 hp), h1, h2, zero_mul, mul_zero,
    add_zero]

/-- The Gaussian weight of the graph times a product of functions `y` and `s`, and its
derivative, are bounded by a polynomial times the Gaussian of the graph. -/
theorem Graph.exists_ysProd_weight_bound {κ : Type*} (G : Graph (n + 1) m) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) (S : Finset κ) (fy : κ → Fin m × Fin H)
    (R : Finset (Fin m × Fin T)) :
    ∃ (C : ℝ) (k : ℕ), ∀ x : Fin n → Space H T,
      ‖G.ysProd S fy R (x, t) * G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖
          ≤ C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t)
        ∧ ‖fderiv ℝ (fun p => G.ysProd S fy R p * G.anchoredWeight 0 0 p)
            ((x, t) : GraphSpace n m H T)‖ ≤ C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t) := by
  obtain ⟨κπ, hκπ⟩ : ∃ κπ : ℂ, κπ = ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : GraphSpace n m H T → ℂ, u = G.anchoredExponent 0 0 := ⟨_, rfl⟩
  have hup : Poly1 (posTimes m) u := hu ▸ G.poly1_anchoredExponent 0 0
  have hM : Poly1 (posTimes m) (G.ysProd (H := H) (T := T) S fy R) := G.poly1_ysProd S fy R
  have hW : ∀ p : GraphSpace n m H T, G.anchoredWeight 0 0 p = κπ * exp (u p) := fun p => by
    rw [hκπ, hu]
    exact G.anchoredWeight_eq 0 0 p
  have hWd : ∀ x : Fin n → Space H T, HasFDerivAt (fun p => G.anchoredWeight 0 0 p)
      ((κπ * exp (u (x, t))) • fderiv ℝ u (x, t)) (x, t) := fun x => by
    have h := ((hup.1 x t ht).hasFDerivAt.cexp).const_mul κπ
    rw [smul_smul] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => hW p)
  have hMd : ∀ x : Fin n → Space H T, DifferentiableAt ℝ (G.ysProd S fy R) (x, t) :=
    fun x => hM.1 x t ht
  have hnormW : ∀ x : Fin n → Space H T, ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖
      = (Real.pi ^ (-(T : ℝ) / 2)) ^ m * Real.exp (-G.quad x t) :=
    fun x => G.norm_anchoredWeight_zero x ht
  have hS : ({t} : Set (Fin m → ℝ)) ⊆ posTimes m := Set.singleton_subset_iff.mpr ht
  obtain ⟨⟨C₁, k₁, h₁⟩, ⟨C₂, k₂, h₂⟩⟩ := hM.2 {t} isCompact_singleton hS
  obtain ⟨-, ⟨C₃, k₃, h₃⟩⟩ := hup.2 {t} isCompact_singleton hS
  obtain ⟨cπ, hcπ⟩ : ∃ cπ : ℝ, cπ = (Real.pi ^ (-(T : ℝ) / 2)) ^ m := ⟨_, rfl⟩
  have hcπ0 : 0 ≤ cπ := hcπ ▸ pow_nonneg (Real.rpow_nonneg Real.pi_pos.le _) m
  refine ⟨cπ * (|C₁| + |C₁| * |C₃| + |C₂|), k₁ + k₂ + k₃, fun x => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 + ‖x‖ := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [hr]
    linarith [norm_nonneg x]
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.exp (-G.quad x t) := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := hg ▸ (Real.exp_pos _).le
  have hpow : ∀ k : ℕ, k ≤ k₁ + k₂ + k₃ → r ^ k ≤ r ^ (k₁ + k₂ + k₃) :=
    fun k hk => pow_le_pow_right₀ hr1 hk
  have hK : (0 : ℝ) ≤ r ^ (k₁ + k₂ + k₃) := pow_nonneg hr0 _
  have b₁ : ‖G.ysProd S fy R ((x, t) : GraphSpace n m H T)‖ ≤ |C₁| * r ^ (k₁ + k₂ + k₃) := by
    refine (h₁ x t rfl).trans ?_
    rw [← hr]
    exact mul_le_mul (le_abs_self C₁) (hpow k₁ (by omega)) (pow_nonneg hr0 _) (abs_nonneg _)
  have b₂ : ‖fderiv ℝ (G.ysProd S fy R) ((x, t) : GraphSpace n m H T)‖
      ≤ |C₂| * r ^ (k₁ + k₂ + k₃) := by
    refine (h₂ x t rfl).trans ?_
    rw [← hr]
    exact mul_le_mul (le_abs_self C₂) (hpow k₂ (by omega)) (pow_nonneg hr0 _) (abs_nonneg _)
  have b₁' : ‖G.ysProd S fy R ((x, t) : GraphSpace n m H T)‖ ≤ |C₁| * r ^ k₁ := by
    refine (h₁ x t rfl).trans ?_
    rw [← hr]
    exact mul_le_mul_of_nonneg_right (le_abs_self C₁) (pow_nonneg hr0 _)
  have b₃ : ‖fderiv ℝ u ((x, t) : GraphSpace n m H T)‖ ≤ |C₃| * r ^ k₃ := by
    refine (h₃ x t rfl).trans ?_
    rw [← hr]
    exact mul_le_mul_of_nonneg_right (le_abs_self C₃) (pow_nonneg hr0 _)
  have hWn : ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖ = cπ * g := by
    rw [hnormW x, hcπ, hg]
  have hcg : 0 ≤ cπ * g := mul_nonneg hcπ0 hg0
  constructor
  · rw [norm_mul, hWn, ← hr, ← hg]
    calc ‖G.ysProd S fy R ((x, t) : GraphSpace n m H T)‖ * (cπ * g)
        ≤ (|C₁| * r ^ (k₁ + k₂ + k₃)) * (cπ * g) := mul_le_mul_of_nonneg_right b₁ hcg
      _ ≤ cπ * (|C₁| + |C₁| * |C₃| + |C₂|) * r ^ (k₁ + k₂ + k₃) * g := by
          have hextra : 0 ≤ cπ * (|C₁| * |C₃| + |C₂|) * r ^ (k₁ + k₂ + k₃) * g :=
            mul_nonneg (mul_nonneg (mul_nonneg hcπ0 (add_nonneg
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))) hK) hg0
          nlinarith [hextra]
  · have hfd : fderiv ℝ (fun p => G.ysProd S fy R p * G.anchoredWeight 0 0 p)
          ((x, t) : GraphSpace n m H T)
        = G.ysProd S fy R (x, t) • ((κπ * exp (u (x, t))) • fderiv ℝ u (x, t))
          + G.anchoredWeight 0 0 (x, t) • fderiv ℝ (G.ysProd S fy R) (x, t) := by
      rw [fderiv_fun_mul (hMd x) (hWd x).differentiableAt, (hWd x).fderiv]
    have hκW : ‖κπ * exp (u ((x, t) : GraphSpace n m H T))‖ = cπ * g := by
      rw [← hW, hWn]
    have hprod : r ^ k₁ * r ^ k₃ ≤ r ^ (k₁ + k₂ + k₃) := by
      rw [← pow_add]
      exact hpow _ (by omega)
    rw [hfd, ← hr, ← hg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, hκW, hWn]
    have t1 : ‖G.ysProd S fy R ((x, t) : GraphSpace n m H T)‖
          * (cπ * g * ‖fderiv ℝ u ((x, t) : GraphSpace n m H T)‖)
        ≤ (|C₁| * r ^ k₁) * (cπ * g * (|C₃| * r ^ k₃)) :=
      mul_le_mul b₁' (mul_le_mul_of_nonneg_left b₃ hcg)
        (mul_nonneg hcg (norm_nonneg _))
        (mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _))
    have t2 : cπ * g * ‖fderiv ℝ (G.ysProd S fy R) ((x, t) : GraphSpace n m H T)‖
        ≤ cπ * g * (|C₂| * r ^ (k₁ + k₂ + k₃)) := mul_le_mul_of_nonneg_left b₂ hcg
    have t3 : (|C₁| * r ^ k₁) * (cπ * g * (|C₃| * r ^ k₃))
        ≤ cπ * g * (|C₁| * |C₃|) * r ^ (k₁ + k₂ + k₃) := by
      have h : (|C₁| * r ^ k₁) * (cπ * g * (|C₃| * r ^ k₃))
          = cπ * g * (|C₁| * |C₃|) * (r ^ k₁ * r ^ k₃) := by ring
      rw [h]
      exact mul_le_mul_of_nonneg_left hprod
        (mul_nonneg hcg (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    have t4 : 0 ≤ cπ * |C₁| * r ^ (k₁ + k₂ + k₃) * g :=
      mul_nonneg (mul_nonneg (mul_nonneg hcπ0 (abs_nonneg _)) hK) hg0
    nlinarith [t1, t2, t3, t4]


/-- The Gaussian weight times a product of functions `y` and `s` is differentiable where the
Schwinger times are positive. -/
theorem Graph.differentiableAt_ysProd_weight {κ : Type*} (G : Graph (n + 1) m)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) (S : Finset κ) (fy : κ → Fin m × Fin H)
    (R : Finset (Fin m × Fin T)) (x : Fin n → Space H T) :
    DifferentiableAt ℝ (fun p : GraphSpace n m H T =>
      G.ysProd S fy R p * G.anchoredWeight 0 0 p) (x, t) := by
  have hup : Poly1 (posTimes m) (G.anchoredExponent (H := H) (T := T) 0 0) :=
    G.poly1_anchoredExponent 0 0
  have hW : (fun p : GraphSpace n m H T => G.anchoredWeight 0 0 p)
      = fun p => ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m * exp (G.anchoredExponent 0 0 p) :=
    funext fun p => G.anchoredWeight_eq 0 0 p
  have hWd : DifferentiableAt ℝ (fun p : GraphSpace n m H T => G.anchoredWeight 0 0 p)
      (x, t) := by
    rw [hW]
    exact ((hup.1 x t ht).cexp).const_mul _
  exact ((G.poly1_ysProd S fy R).1 x t ht).fun_mul hWd

/-- A tame function times the Gaussian weight and functions `y` and `s` is integrable. -/
theorem Graph.Tame.integrable_mul_ysProd {κ : Type*} {G : Graph (n + 1) m} {t : Fin m → ℝ}
    {f : (Fin n → Space H T) → ℂ} (hf : G.Tame t f) (ht : ∀ e, 0 < t e) (S : Finset κ)
    (fy : κ → Fin m × Fin H) (R : Finset (Fin m × Fin T)) :
    Integrable (fun x : Fin n → Space H T =>
      f x * (G.ysProd S fy R (x, t) * G.anchoredWeight 0 0 (x, t))) volume := by
  obtain ⟨C, k, hC⟩ := G.exists_ysProd_weight_bound (T := T) ht S fy R
  have hcont : Continuous fun x : Fin n → Space H T =>
      G.ysProd S fy R (x, t) * G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T) :=
    continuous_fibre_of_differentiableAt
      (f := fun p : GraphSpace n m H T => G.ysProd S fy R p * G.anchoredWeight 0 0 p)
      fun x => G.differentiableAt_ysProd_weight ht S fy R x
  refine hf.integrable (hf.1.continuous.mul hcont).aestronglyMeasurable C k fun x => ?_
  rw [norm_mul]
  exact mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) (hC x).1 (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **The Gaussian weight of the graph times a product of functions `y` and `s` is a
weight.** -/
theorem Graph.isWeight_ysProd {κ : Type*} (G : Graph (n + 1) m) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) (a : Fin H) (S : Finset κ) (fy : κ → Fin m × Fin H)
    (R : Finset (Fin m × Fin T)) :
    G.IsWeight t a (fun p => G.ysProd S fy R p * G.anchoredWeight 0 0 p) := by
  obtain ⟨κπ, hκπ⟩ : ∃ κπ : ℂ, κπ = ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : GraphSpace n m H T → ℂ, u = G.anchoredExponent 0 0 := ⟨_, rfl⟩
  have hup : Poly1 (posTimes m) u := hu ▸ G.poly1_anchoredExponent 0 0
  have hM : Poly1 (posTimes m) (G.ysProd (H := H) (T := T) S fy R) := G.poly1_ysProd S fy R
  have hW : ∀ p : GraphSpace n m H T, G.anchoredWeight 0 0 p = κπ * exp (u p) := fun p => by
    rw [hκπ, hu]
    exact G.anchoredWeight_eq 0 0 p
  have hWd : ∀ x : Fin n → Space H T, HasFDerivAt (fun p => G.anchoredWeight 0 0 p)
      ((κπ * exp (u (x, t))) • fderiv ℝ u (x, t)) (x, t) := fun x => by
    have h := ((hup.1 x t ht).hasFDerivAt.cexp).const_mul κπ
    rw [smul_smul] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => hW p)
  have hMd : ∀ x : Fin n → Space H T, DifferentiableAt ℝ (G.ysProd S fy R) (x, t) :=
    fun x => hM.1 x t ht
  have hnormW : ∀ x : Fin n → Space H T, ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖
      = (Real.pi ^ (-(T : ℝ) / 2)) ^ m * Real.exp (-G.quad x t) :=
    fun x => G.norm_anchoredWeight_zero x ht
  refine ⟨fun x => (hMd x).fun_mul (hWd x).differentiableAt, fun v j x => ?_, ?_⟩
  · -- the holomorphic derivative
    have hDW : (holFrame v a).deriv j (fun p => G.anchoredWeight 0 0 p) (x, t)
        = G.anchoredWeight 0 0 (x, t) * (-2 * G.shiftFun v a (x, t)) := by
      have hDu : (holFrame v a).deriv j u (x, t) = -2 * G.shiftFun v a (x, t) := by
        rw [hu, G.holDeriv_anchoredExponent 0 0 v a j (p := (x, t)) ht]
        simp
      rw [← hDu]
      simp only [Frame.deriv]
      rw [(hWd x).fderiv, hW]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [Frame.deriv_mul _ _ (hMd x) (hWd x).differentiableAt,
      G.holDeriv_ysProd S fy R v a j (p := (x, t)) ht, hDW]
    ring
  · exact G.exists_ysProd_weight_bound ht S fy R

end HTProof
