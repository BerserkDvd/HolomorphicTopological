module

public import HTProof.Universal.GraphCurrent
public import HTProof.Analysis.Enveloped

/-!
# Trading every function `y` for a holomorphic derivative

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(a,b). No field appears here.

Let `f` be a smooth function of the positions all of whose derivatives are bounded by
multiples of an envelope `g` (`Enveloped g f`), and let the envelope times the Gaussian of the
graph have a Gaussian bound in all the positions (`Graph.GaussEnv`).

* `Graph.norm_integral_ysProd_le`: the integral of `f` times a word of `k` functions `y` along
  edges, times functions `s` and the Gaussian weight, is bounded by `Graph.wirtBound`: the sum,
  over the ways to assign a vertex to each `y`, of `4^k` times the modulus of the integral of
  the corresponding iterated Wirtinger derivative of `f`, with no `y` left.
* `Graph.exists_norm_integral_ysProd_le`: hence it is at most a constant times the integral of
  the envelope against the moduli of the functions `s` and of the weight. The constant depends
  on `f` and `k` only: not on the graph, the Schwinger times, the edges of the word or the
  functions `s`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The Wirtinger derivative of an enveloped function is enveloped. -/
theorem Enveloped.wirt {g : (Fin n → Space H T) → ℝ} {f : (Fin n → Space H T) → ℂ}
    (hf : Enveloped g f) (v : Fin n) (a : Fin H) : Enveloped g (wirt v a f) := by
  have h := ((hf.fderiv_apply (Pi.single v (Pi.single a 1, 0))).add
    ((hf.fderiv_apply (Pi.single v (Pi.single a (-I), 0))).const_mul I)).const_mul (1 / 2)
  have hfun : HTProof.wirt v a f = fun x => (1 / 2 : ℂ)
      * (fderiv ℝ f x (Pi.single v (Pi.single a 1, 0))
        + I * fderiv ℝ f x (Pi.single v (Pi.single a (-I), 0))) := by
    funext x
    simp only [HTProof.wirt]
    ring
  rw [hfun]
  exact h

/-- The envelope `g`, times the Gaussian of the graph at the Schwinger times `t`, has a
Gaussian bound in all the positions. -/
def Graph.GaussEnv (G : Graph (n + 1) m) (t : Fin m → ℝ) (g : (Fin n → Space H T) → ℝ) : Prop :=
  ∃ B c C : ℝ, 0 < c ∧ ∀ x,
    g x * Real.exp (-G.quad x t) ≤ C * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)

/-- A function with such an envelope is tame. -/
theorem Graph.GaussEnv.tame {G : Graph (n + 1) m} {t : Fin m → ℝ}
    {g : (Fin n → Space H T) → ℝ} (hG : G.GaussEnv t g) (hg0 : ∀ x, 0 ≤ g x)
    {f : (Fin n → Space H T) → ℂ} (hf : Enveloped g f) : G.Tame t f := by
  obtain ⟨B, c, C, hc, hb⟩ := hG
  obtain ⟨C₀, h₀⟩ := hf.exists_norm_le
  obtain ⟨C₁, h₁⟩ := hf.exists_norm_fderiv_le
  refine ⟨hf.differentiable, B, c, (|C₀| + |C₁|) * C, hc, fun x => ?_⟩
  have h0 : ‖f x‖ ≤ |C₀| * g x :=
    (h₀ x).trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (hg0 x))
  have h1 : ‖fderiv ℝ f x‖ ≤ |C₁| * g x :=
    (h₁ x).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (hg0 x))
  calc (‖f x‖ + ‖fderiv ℝ f x‖) * Real.exp (-G.quad x t)
      ≤ ((|C₀| + |C₁|) * g x) * Real.exp (-G.quad x t) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        linarith
    _ = (|C₀| + |C₁|) * (g x * Real.exp (-G.quad x t)) := by ring
    _ ≤ (|C₀| + |C₁|) * (C * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hb x) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (|C₀| + |C₁|) * C * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) := by ring

/-- A product of functions `s` along edges. -/
noncomputable def Graph.sProd (G : Graph (n + 1) m) (R : Finset (Fin m × Fin T))
    (p : GraphSpace n m H T) : ℂ :=
  ∏ j ∈ R, sCoord j.2 (G.anchoredEdgeMap j.1 p)

/-- The Gaussian weight of the graph times a product of functions `s` is a weight. -/
theorem Graph.isWeight_sProd (G : Graph (n + 1) m) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (a : Fin H) (R : Finset (Fin m × Fin T)) :
    G.IsWeight t a (fun p => G.sProd R p * G.anchoredWeight 0 0 p) := by
  have h := G.isWeight_ysProd ht a (∅ : Finset (Fin 0)) Fin.elim0 R
  have hfun : (fun p : GraphSpace n m H T =>
      G.ysProd (∅ : Finset (Fin 0)) Fin.elim0 R p * G.anchoredWeight 0 0 p)
      = fun p => G.sProd R p * G.anchoredWeight 0 0 p := by
    funext p
    simp [Graph.ysProd, Graph.sProd]
  rw [hfun] at h
  exact h

/-- The envelope times the moduli of the functions `s` and of the weight is integrable. -/
theorem Graph.GaussEnv.integrable_mul {G : Graph (n + 1) m} {t : Fin m → ℝ}
    {g : (Fin n → Space H T) → ℝ} (hG : G.GaussEnv t g) (hg0 : ∀ x, 0 ≤ g x)
    (hgc : Continuous g) (ht : ∀ e, 0 < t e) (R : Finset (Fin m × Fin T)) :
    Integrable (fun x : Fin n → Space H T =>
      g x * (‖G.sProd R (x, t)‖ * ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖))
      volume := by
  classical
  by_cases hH : 0 < H
  · have hΨ := G.isWeight_sProd (T := T) ht (⟨0, hH⟩ : Fin H) R
    obtain ⟨C, k, hC⟩ := hΨ.bound
    obtain ⟨B, c, C', hc, hb⟩ := hG
    have hcont : Continuous fun x : Fin n → Space H T =>
        g x * ‖G.sProd R (x, t) * G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖ :=
      hgc.mul hΨ.continuous_slice.norm
    have hfun : (fun x : Fin n → Space H T =>
        g x * (‖G.sProd R (x, t)‖ * ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖))
        = fun x => g x * ‖G.sProd R (x, t)
          * G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖ := by
      funext x
      rw [norm_mul]
    rw [hfun]
    refine ((integrable_exp_norm volume (B + k) hc).const_mul (|C| * C')).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have hpow : (1 + ‖x‖) ^ k ≤ Real.exp (k * ‖x‖) := one_add_norm_pow_le_exp x k
    have hCk : C * (1 + ‖x‖) ^ k ≤ |C| * Real.exp (k * ‖x‖) :=
      mul_le_mul (le_abs_self C) hpow (pow_nonneg (by positivity) k) (abs_nonneg C)
    rw [Real.norm_of_nonneg (mul_nonneg (hg0 x) (norm_nonneg _))]
    calc g x * ‖G.sProd R (x, t) * G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖
        ≤ g x * (C * (1 + ‖x‖) ^ k * Real.exp (-G.quad x t)) :=
          mul_le_mul_of_nonneg_left (hC x).1 (hg0 x)
      _ ≤ g x * (|C| * Real.exp (k * ‖x‖) * Real.exp (-G.quad x t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hCk (Real.exp_pos _).le) (hg0 x)
      _ = |C| * Real.exp (k * ‖x‖) * (g x * Real.exp (-G.quad x t)) := by ring
      _ ≤ |C| * Real.exp (k * ‖x‖) * (C' * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hb x) (mul_nonneg (abs_nonneg C) (Real.exp_pos _).le)
      _ = |C| * C' * Real.exp ((B + k) * ‖x‖ - c * ‖x‖ ^ 2) := by
          have he : Real.exp (k * ‖x‖) * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)
              = Real.exp ((B + k) * ‖x‖ - c * ‖x‖ ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [← he]
          ring
  · -- without holomorphic directions the same bound holds with the weight for `H = 0`
    have hH0 : H = 0 := Nat.eq_zero_of_not_pos hH
    subst hH0
    obtain ⟨B, c, C', hc, hb⟩ := hG
    have hsP : Poly1 (posTimes m) (G.sProd (H := 0) (T := T) R) :=
      Poly1.finset_prod R (fun j p => sCoord j.2 (G.anchoredEdgeMap j.1 p))
        fun j _ => (poly2_sCoord (G.anchoredEdgeMap j.1) j.1 (fun _ => rfl) j.2).1
    have hS : ({t} : Set (Fin m → ℝ)) ⊆ posTimes m := Set.singleton_subset_iff.mpr ht
    obtain ⟨⟨C, k, hC⟩, -⟩ := hsP.2 {t} isCompact_singleton hS
    have hWn : ∀ x : Fin n → Space 0 T,
        ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m 0 T)‖
          = (Real.pi ^ (-(T : ℝ) / 2)) ^ m * Real.exp (-G.quad x t) :=
      fun x => G.norm_anchoredWeight_zero x ht
    obtain ⟨cπ, hcπ⟩ : ∃ cπ : ℝ, cπ = (Real.pi ^ (-(T : ℝ) / 2)) ^ m := ⟨_, rfl⟩
    have hcπ0 : 0 ≤ cπ := hcπ ▸ pow_nonneg (Real.rpow_nonneg Real.pi_pos.le _) m
    have hsc : Continuous fun x : Fin n → Space 0 T => G.sProd R ((x, t) : GraphSpace n m 0 T) :=
      continuous_fibre_of_differentiableAt fun x => hsP.1 x t ht
    have hfun : (fun x : Fin n → Space 0 T =>
        g x * (‖G.sProd R (x, t)‖ * ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m 0 T)‖))
        = fun x => g x * (‖G.sProd R (x, t)‖ * (cπ * Real.exp (-G.quad x t))) := by
      funext x
      rw [hWn x, hcπ]
    rw [hfun]
    have hcont : Continuous fun x : Fin n → Space 0 T =>
        g x * (‖G.sProd R ((x, t) : GraphSpace n m 0 T)‖ * (cπ * Real.exp (-G.quad x t))) :=
      hgc.mul (hsc.norm.mul (continuous_const.mul
        (Real.continuous_exp.comp (G.continuous_quad t).neg)))
    refine ((integrable_exp_norm volume (B + k) hc).const_mul (|C| * cπ * C')).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have hpow : (1 + ‖x‖) ^ k ≤ Real.exp (k * ‖x‖) := one_add_norm_pow_le_exp x k
    have hCk : C * (1 + ‖x‖) ^ k ≤ |C| * Real.exp (k * ‖x‖) :=
      mul_le_mul (le_abs_self C) hpow (pow_nonneg (by positivity) k) (abs_nonneg C)
    have hsb : ‖G.sProd R ((x, t) : GraphSpace n m 0 T)‖ ≤ |C| * Real.exp (k * ‖x‖) :=
      (hC x t rfl).trans hCk
    have hE : 0 ≤ cπ * Real.exp (-G.quad x t) := mul_nonneg hcπ0 (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg (hg0 x) (mul_nonneg (norm_nonneg _) hE))]
    calc g x * (‖G.sProd R ((x, t) : GraphSpace n m 0 T)‖ * (cπ * Real.exp (-G.quad x t)))
        ≤ g x * ((|C| * Real.exp (k * ‖x‖)) * (cπ * Real.exp (-G.quad x t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsb hE) (hg0 x)
      _ = |C| * cπ * Real.exp (k * ‖x‖) * (g x * Real.exp (-G.quad x t)) := by ring
      _ ≤ |C| * cπ * Real.exp (k * ‖x‖) * (C' * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hb x)
            (mul_nonneg (mul_nonneg (abs_nonneg C) hcπ0) (Real.exp_pos _).le)
      _ = |C| * cπ * C' * Real.exp ((B + k) * ‖x‖ - c * ‖x‖ ^ 2) := by
          have he : Real.exp (k * ‖x‖) * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)
              = Real.exp ((B + k) * ‖x‖ - c * ‖x‖ ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [← he]
          ring

/-- **The bound left when every function `y` has been traded for a Wirtinger derivative**: for
a word of holomorphic directions, the sum over the vertices, at each step, of four times the
bound for the Wirtinger derivative of the function. With the empty word it is the modulus of
the integral of the function against the functions `s` and the weight. -/
noncomputable def Graph.wirtBound (G : Graph (n + 1) m) (t : Fin m → ℝ)
    (R : Finset (Fin m × Fin T)) :
    (k : ℕ) → (Fin k → Fin H) → ((Fin n → Space H T) → ℂ) → ℝ
  | 0, _, f => ‖∫ x : Fin n → Space H T,
      f x * (G.sProd R (x, t) * G.anchoredWeight 0 0 (x, t))‖
  | k + 1, dirs, f =>
      4 * ∑ v, Graph.wirtBound G t R k (Fin.tail dirs) (wirt v (dirs 0) f)

/-- **Every function `y` is traded for a Wirtinger derivative.** -/
theorem Graph.norm_integral_ysProd_le (G : Graph (n + 1) m) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) {g : (Fin n → Space H T) → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hG : G.GaussEnv t g) (R : Finset (Fin m × Fin T)) :
    ∀ (k : ℕ) (q : Fin k → Fin m × Fin H) (f : (Fin n → Space H T) → ℂ), Enveloped g f →
      ‖∫ x : Fin n → Space H T,
          f x * (G.ysProd Finset.univ q R (x, t) * G.anchoredWeight 0 0 (x, t))‖
        ≤ G.wirtBound t R k (fun i => (q i).2) f := by
  intro k
  induction k with
  | zero =>
    intro q f _
    rw [Graph.wirtBound]
    refine le_of_eq ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [Graph.ysProd, Graph.sProd]
  | succ k ih =>
    intro q f hf
    have hsplit : ∀ p : GraphSpace n m H T, G.ysProd Finset.univ q R p
        = yCoord (q 0).2 (G.anchoredEdgeMap (q 0).1 p)
          * G.ysProd Finset.univ (Fin.tail q) R p := by
      intro p
      simp only [Graph.ysProd, Fin.prod_univ_succ, Fin.tail]
      ring
    have hΨ := G.isWeight_ysProd (T := T) ht (q 0).2 (Finset.univ : Finset (Fin k))
      (Fin.tail q) R
    have hb := hΨ.norm_integral_yCoord_le (hG.tame hg0 hf) ht (q 0).1
    have hint : ∫ x : Fin n → Space H T,
          f x * (G.ysProd Finset.univ q R (x, t) * G.anchoredWeight 0 0 (x, t))
        = ∫ x : Fin n → Space H T, f x * (yCoord (q 0).2 (G.anchoredEdgeMap (q 0).1 (x, t))
          * (G.ysProd Finset.univ (Fin.tail q) R (x, t) * G.anchoredWeight 0 0 (x, t))) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hsplit]
      ring
    rw [hint, Graph.wirtBound]
    refine hb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (by norm_num))
    exact ih (Fin.tail q) (wirt v (q 0).2 f) (hf.wirt v (q 0).2)

/-- The bound is at most a constant, which depends on the function and the word of directions
only, times the integral of the envelope against the moduli of the functions `s` and of the
weight. -/
theorem Graph.exists_wirtBound_le {g : (Fin n → Space H T) → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hgc : Continuous g) :
    ∀ (k : ℕ) (dirs : Fin k → Fin H) (f : (Fin n → Space H T) → ℂ), Enveloped g f →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Graph (n + 1) m) (t : Fin m → ℝ), (∀ e, 0 < t e) →
        G.GaussEnv t g → ∀ R : Finset (Fin m × Fin T),
          G.wirtBound t R k dirs f ≤ C * ∫ x : Fin n → Space H T,
            g x * (‖G.sProd R (x, t)‖ * ‖G.anchoredWeight 0 0 (x, t)‖) := by
  intro k
  induction k with
  | zero =>
    intro dirs f hf
    obtain ⟨C₀, h₀⟩ := hf.exists_norm_le
    refine ⟨|C₀|, abs_nonneg _, fun G t ht hG R => ?_⟩
    rw [Graph.wirtBound, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
      ((hG.integrable_mul hg0 hgc ht R).const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    have e : ‖f x * (G.sProd R (x, t) * G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T))‖
        = ‖f x‖ * (‖G.sProd R (x, t)‖
          * ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖) := by
      rw [norm_mul, norm_mul]
    have hfx : ‖f x‖ ≤ |C₀| * g x :=
      (h₀ x).trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (hg0 x))
    calc ‖f x * (G.sProd R (x, t) * G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T))‖
        = ‖f x‖ * (‖G.sProd R (x, t)‖
          * ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖) := e
      _ ≤ (|C₀| * g x) * (‖G.sProd R (x, t)‖
          * ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖) :=
          mul_le_mul_of_nonneg_right hfx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = |C₀| * (g x * (‖G.sProd R (x, t)‖
          * ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖)) := by ring
  | succ k ih =>
    intro dirs f hf
    choose C hC0 hC using fun v : Fin n =>
      ih (Fin.tail dirs) (wirt v (dirs 0) f) (hf.wirt v (dirs 0))
    refine ⟨4 * ∑ v, C v, mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ => hC0 v),
      fun G t ht hG R => ?_⟩
    rw [Graph.wirtBound, mul_assoc, Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun v _ => hC v G t ht hG R) (by norm_num)

/-- **Integrals with a word of functions `y` are bounded without them.** For an enveloped
function `f` and a number `k` of functions `y` there is a constant such that, for every graph
and all Schwinger times for which the envelope has a Gaussian bound, the integral of `f` times
`k` functions `y` along edges, functions `s` and the Gaussian weight is at most the constant
times the integral of the envelope against the moduli of the functions `s` and of the
weight. -/
theorem Graph.exists_norm_integral_ysProd_le {g : (Fin n → Space H T) → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgc : Continuous g) {f : (Fin n → Space H T) → ℂ}
    (hf : Enveloped g f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Graph (n + 1) m) (t : Fin m → ℝ), (∀ e, 0 < t e) →
      G.GaussEnv t g → ∀ (q : Fin k → Fin m × Fin H) (R : Finset (Fin m × Fin T)),
        ‖∫ x : Fin n → Space H T,
            f x * (G.ysProd Finset.univ q R (x, t) * G.anchoredWeight 0 0 (x, t))‖
          ≤ C * ∫ x : Fin n → Space H T,
            g x * (‖G.sProd R (x, t)‖ * ‖G.anchoredWeight 0 0 (x, t)‖) := by
  choose C hC0 hC using fun dirs : Fin k → Fin H =>
    Graph.exists_wirtBound_le (m := m) hg0 hgc k dirs f hf
  refine ⟨∑ dirs, C dirs, Finset.sum_nonneg fun dirs _ => hC0 dirs, fun G t ht hG q R => ?_⟩
  have hI : 0 ≤ ∫ x : Fin n → Space H T,
      g x * (‖G.sProd R (x, t)‖ * ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖) :=
    integral_nonneg fun x => mul_nonneg (hg0 x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine (G.norm_integral_ysProd_le ht hg0 hG R k q f hf).trans
    ((hC (fun i => (q i).2) G t ht hG R).trans (mul_le_mul_of_nonneg_right ?_ hI))
  exact Finset.single_le_sum (f := C) (fun dirs _ => hC0 dirs) (Finset.mem_univ _)

/-- A product over a finite set of functions `y` is a product over a word. -/
theorem Graph.ysProd_eq_univ {κ : Type*} (G : Graph (n + 1) m) (S : Finset κ)
    (fy : κ → Fin m × Fin H) (R : Finset (Fin m × Fin T)) (p : GraphSpace n m H T) :
    G.ysProd S fy R p
      = G.ysProd Finset.univ (fun j : Fin S.card => fy (S.equivFin.symm j)) R p := by
  simp only [Graph.ysProd]
  congr 1
  rw [← Finset.prod_coe_sort S fun i => yCoord (fy i).2 (G.anchoredEdgeMap (fy i).1 p)]
  exact Fintype.prod_equiv S.equivFin _ _ fun i => by simp

/-- The bound of `Graph.exists_norm_integral_ysProd_le` for a product of functions `y` over any
finite set: the constant depends on the function and on the number of functions `y` only. -/
theorem Graph.exists_norm_integral_ysProd_finset_le {g : (Fin n → Space H T) → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgc : Continuous g) {f : (Fin n → Space H T) → ℂ}
    (hf : Enveloped g f) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Graph (n + 1) m) (t : Fin m → ℝ), (∀ e, 0 < t e) →
      G.GaussEnv t g → ∀ {κ : Type} (S : Finset κ) (fy : κ → Fin m × Fin H)
        (R : Finset (Fin m × Fin T)), S.card = N →
        ‖∫ x : Fin n → Space H T,
            f x * (G.ysProd S fy R (x, t) * G.anchoredWeight 0 0 (x, t))‖
          ≤ C * ∫ x : Fin n → Space H T,
            g x * (‖G.sProd R (x, t)‖ * ‖G.anchoredWeight 0 0 (x, t)‖) := by
  obtain ⟨C, hC0, hC⟩ := Graph.exists_norm_integral_ysProd_le (m := m) hg0 hgc hf N
  refine ⟨C, hC0, fun G t ht hG κ S fy R hS => ?_⟩
  subst hS
  have h := hC G t ht hG (fun j : Fin S.card => fy (S.equivFin.symm j)) R
  simp only [← G.ysProd_eq_univ S fy R] at h
  exact h

end HTProof
