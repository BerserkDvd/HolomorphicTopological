module

public import HTProof.Universal.GraphTestBox

/-!
# The integral of test data is continuous in the Schwinger times

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(a,b). No field appears here.

* `Graph.exists_gauss_append_le`: the Gaussian of an auxiliary graph times the Gaussian of the
  graph has a Gaussian bound in all the positions, uniformly for bounded Schwinger times, if
  the graph with the auxiliary graph is connected.
* `Graph.gauss1_envelope_weight`: a function with the envelope of the auxiliary graph, times
  the Gaussian weight of the graph, has Gaussian bounds with its derivative, uniformly over
  compact sets of positive Schwinger times.
* `Graph.continuousAt_coeff_wA`: hence each coefficient of the integral of test data with such
  an envelope is continuous where all Schwinger times are positive.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m mA H T k : ℕ}

/-- **A Gaussian bound uniform in bounded Schwinger times.** -/
theorem Graph.exists_gauss_append_le (G : Graph (n + 1) m) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b) {M : ℝ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : Fin m → ℝ, (∀ e, 0 < t e ∧ t e ≤ M) → ∀ x : Fin n → Space H T,
      Real.exp (-A.quad x τ) * Real.exp (-G.quad x t) ≤ Real.exp (-(c * ‖x‖ ^ 2)) := by
  obtain ⟨K, hK, hb⟩ := (G.append A).exists_quadratic_bound (H := H) (T := T) hGA
  obtain ⟨Mx, hMx⟩ : ∃ Mx : ℝ, Mx = M + ∑ b, τ b := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ b, τ b := Finset.sum_nonneg fun b _ => (hτ b).le
  have hM0 : 0 < Mx := by
    rw [hMx]
    linarith
  have hKM : 0 < K ^ 2 * Mx := mul_pos (pow_pos hK 2) hM0
  refine ⟨1 / (K ^ 2 * Mx), one_div_pos.mpr hKM, fun t ht x => ?_⟩
  obtain ⟨tt, htt⟩ : ∃ tt : Fin (m + mA) → ℝ, tt = Fin.append t τ := ⟨_, rfl⟩
  have hle : ∀ e, 0 < tt e ∧ tt e ≤ Mx := by
    intro e
    rw [htt]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) e
    · rw [Fin.append_left]
      exact ⟨(ht i).1, by rw [hMx]; linarith [(ht i).2]⟩
    · rw [Fin.append_right]
      refine ⟨hτ j, ?_⟩
      have h := Finset.single_le_sum (f := τ) (fun b _ => (hτ b).le) (Finset.mem_univ j)
      rw [hMx]
      linarith
  have h1 := hb Mx tt hM0 hle x
  have h2 : ∑ e, ‖(G.append A).anchoredDiff x e‖ ^ 2 / tt e ≤ (G.append A).quad x tt :=
    Finset.sum_le_sum fun e _ =>
      div_le_div_of_nonneg_right (Space.norm_sq_le_esq _) (hle e).1.le
  have h3 : ‖x‖ ^ 2 ≤ K ^ 2 * Mx * (G.append A).quad x tt :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hKM.le)
  have h4 : 1 / (K ^ 2 * Mx) * ‖x‖ ^ 2 ≤ (G.append A).quad x tt := by
    rw [one_div, inv_mul_le_iff₀ hKM]
    exact h3
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hq : (G.append A).quad x tt = G.quad x t + A.quad x τ := by
    rw [htt]
    exact G.quad_append A x t τ
  linarith

/-- **An enveloped function times the Gaussian weight has Gaussian bounds, with its
derivative, uniformly over compact sets of positive Schwinger times.** -/
theorem Graph.gauss1_envelope_weight (G : Graph (n + 1) m) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {f : (Fin n → Space H T) → ℂ}
    (hf : Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ)) f) :
    Gauss1 (posTimes m) (fun p : GraphSpace n m H T => f p.1 * G.anchoredWeight 0 0 p) := by
  obtain ⟨κπ, hκπ⟩ : ∃ κπ : ℂ, κπ = ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : GraphSpace n m H T → ℂ, u = G.anchoredExponent 0 0 := ⟨_, rfl⟩
  have hup : Poly1 (posTimes m) u := hu ▸ G.poly1_anchoredExponent 0 0
  have hW : ∀ p : GraphSpace n m H T, G.anchoredWeight 0 0 p = κπ * exp (u p) := fun p => by
    rw [hκπ, hu]
    exact G.anchoredWeight_eq 0 0 p
  have hWd : ∀ x : Fin n → Space H T, ∀ t ∈ posTimes m,
      HasFDerivAt (fun p => G.anchoredWeight 0 0 p)
        ((κπ * exp (u (x, t))) • fderiv ℝ u (x, t)) (x, t) := fun x t ht => by
    have h := ((hup.1 x t ht).hasFDerivAt.cexp).const_mul κπ
    rw [smul_smul] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => hW p)
  have hbd : ∀ p : GraphSpace n m H T, HasFDerivAt (fun p : GraphSpace n m H T => f p.1)
      ((fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ))) p :=
    fun p => (hf.differentiable.differentiableAt.hasFDerivAt).comp p hasFDerivAt_fst
  refine ⟨fun x t ht => (hbd (x, t)).differentiableAt.fun_mul (hWd x t ht).differentiableAt,
    fun S hS hSU => ?_⟩
  obtain ⟨δ, M, hδ, hM, hbox⟩ := exists_box hS hSU
  obtain ⟨c, hc, hE⟩ := G.exists_gauss_append_le (H := H) (T := T) A hGA hτ hM
  have hpos : ∀ t ∈ S, ∀ e, 0 < t e := fun t ht e => lt_of_lt_of_le hδ (hbox t ht e).1
  obtain ⟨E, hEdef⟩ : ∃ E : GraphSpace n m H T → ℝ, E = fun p =>
      Real.exp (-A.quad p.1 τ) * Real.exp (-G.quad p.1 p.2) := ⟨_, rfl⟩
  have hE0 : ∀ p, 0 ≤ E p := fun p => by
    rw [hEdef]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hEg : GaussOn S E := by
    refine ⟨0, c, 1, hc, fun x t ht => ?_⟩
    rw [Real.norm_of_nonneg (hE0 _), one_mul, zero_mul, zero_sub, hEdef]
    exact hE t (fun e => ⟨hpos t ht e, (hbox t ht e).2⟩) x
  obtain ⟨C₀, h₀⟩ := hf.exists_norm_le
  obtain ⟨C₁, h₁⟩ := hf.exists_norm_fderiv_le
  obtain ⟨cπ, hcπ⟩ : ∃ cπ : ℝ, cπ = (Real.pi ^ (-(T : ℝ) / 2)) ^ m := ⟨_, rfl⟩
  have hcπ0 : 0 ≤ cπ := hcπ ▸ pow_nonneg (Real.rpow_nonneg Real.pi_pos.le _) m
  have hWn : ∀ x : Fin n → Space H T, ∀ t ∈ S,
      ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖ = cπ * Real.exp (-G.quad x t) :=
    fun x t ht => by rw [G.norm_anchoredWeight_zero x (hpos t ht), hcπ]
  have hg0 : ∀ x : Fin n → Space H T, 0 ≤ Real.exp (-A.quad x τ) := fun x => (Real.exp_pos _).le
  have hfx : ∀ x, ‖f x‖ ≤ |C₀| * Real.exp (-A.quad x τ) := fun x =>
    (h₀ x).trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (hg0 x))
  have hfx' : ∀ x, ‖fderiv ℝ f x‖ ≤ |C₁| * Real.exp (-A.quad x τ) := fun x =>
    (h₁ x).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (hg0 x))
  constructor
  · -- the value
    refine GaussOn.of_norm_le_mul hEg (PolyGrowthOn.const (X := Fin n → Space H T) (|C₀| * cπ))
      fun x t ht => ?_
    rw [norm_mul, hWn x t ht, Real.norm_of_nonneg (hE0 _), hEdef,
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hcπ0)]
    calc ‖f x‖ * (cπ * Real.exp (-G.quad x t))
        ≤ (|C₀| * Real.exp (-A.quad x τ)) * (cπ * Real.exp (-G.quad x t)) :=
          mul_le_mul_of_nonneg_right (hfx x) (mul_nonneg hcπ0 (Real.exp_pos _).le)
      _ = Real.exp (-A.quad x τ) * Real.exp (-G.quad x t) * (|C₀| * cπ) := by ring
  · -- the derivative
    obtain ⟨Cu, ku, hCu0, hku⟩ := (hup.2 S hS hSU).2.exists_bound
    obtain ⟨qf, hqf⟩ : ∃ qf : GraphSpace n m H T → ℝ, qf = fun p =>
        cπ * (|C₀| * ‖fderiv ℝ u p‖ + |C₁|) := ⟨_, rfl⟩
    have hqf0 : ∀ p, 0 ≤ qf p := fun p => by
      rw [hqf]
      exact mul_nonneg hcπ0 (add_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (abs_nonneg _))
    have hqg : PolyGrowthOn S qf := by
      refine ⟨cπ * (|C₀| * Cu + |C₁|), ku, fun x t ht => ?_⟩
      have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ ku :=
        one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
      have h2 := hku ku le_rfl x t ht
      rw [Real.norm_of_nonneg (hqf0 _), hqf]
      have h3 : |C₀| * ‖fderiv ℝ u ((x, t) : GraphSpace n m H T)‖ + |C₁|
          ≤ (|C₀| * Cu + |C₁|) * (1 + ‖x‖) ^ ku := by
        have h4 : |C₀| * ‖fderiv ℝ u ((x, t) : GraphSpace n m H T)‖
            ≤ |C₀| * (Cu * (1 + ‖x‖) ^ ku) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        have h5 : |C₁| ≤ |C₁| * (1 + ‖x‖) ^ ku := le_mul_of_one_le_right (abs_nonneg _) h1
        linarith
      calc cπ * (|C₀| * ‖fderiv ℝ u ((x, t) : GraphSpace n m H T)‖ + |C₁|)
          ≤ cπ * ((|C₀| * Cu + |C₁|) * (1 + ‖x‖) ^ ku) := mul_le_mul_of_nonneg_left h3 hcπ0
        _ = cπ * (|C₀| * Cu + |C₁|) * (1 + ‖x‖) ^ ku := by ring
    refine GaussOn.of_norm_le_mul hEg hqg fun x t ht => ?_
    have hfd : fderiv ℝ (fun p : GraphSpace n m H T => f p.1 * G.anchoredWeight 0 0 p) (x, t)
        = f x • ((κπ * exp (u (x, t))) • fderiv ℝ u (x, t))
          + G.anchoredWeight 0 0 (x, t) • ((fderiv ℝ f x).comp
            (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ))) := by
      rw [fderiv_fun_mul (hbd (x, t)).differentiableAt (hWd x t (hSU ht)).differentiableAt,
        (hWd x t (hSU ht)).fderiv, (hbd (x, t)).fderiv]
    have hκW : ‖κπ * exp (u ((x, t) : GraphSpace n m H T))‖ = cπ * Real.exp (-G.quad x t) := by
      rw [← hW, hWn x t ht]
    have hcomp : ‖(fderiv ℝ f x).comp
        (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ))‖ ≤ ‖fderiv ℝ f x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
      rw [ContinuousLinearMap.comp_apply]
      exact ((fderiv ℝ f x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le w) (norm_nonneg _))
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.exp (-A.quad x τ) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.exp (-G.quad x t) := ⟨_, rfl⟩
    have hg0' : 0 ≤ g := hg ▸ (Real.exp_pos _).le
    have hw0 : 0 ≤ w := hw ▸ (Real.exp_pos _).le
    have hd0 : 0 ≤ ‖fderiv ℝ u ((x, t) : GraphSpace n m H T)‖ := norm_nonneg _
    rw [hfd, Real.norm_of_nonneg (hE0 _), Real.norm_of_nonneg (hqf0 _), hEdef, hqf]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, hκW, hWn x t ht]
    simp only [← hg, ← hw]
    have t1 : ‖f x‖ * (cπ * w * ‖fderiv ℝ u ((x, t) : GraphSpace n m H T)‖)
        ≤ (|C₀| * g) * (cπ * w * ‖fderiv ℝ u ((x, t) : GraphSpace n m H T)‖) :=
      mul_le_mul_of_nonneg_right (hg ▸ hfx x)
        (mul_nonneg (mul_nonneg hcπ0 hw0) hd0)
    have t2 : cπ * w * ‖(fderiv ℝ f x).comp
          (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ))‖
        ≤ cπ * w * (|C₁| * g) :=
      mul_le_mul_of_nonneg_left (hcomp.trans (hg ▸ hfx' x)) (mul_nonneg hcπ0 hw0)
    calc ‖f x‖ * (cπ * w * ‖fderiv ℝ u ((x, t) : GraphSpace n m H T)‖)
          + cπ * w * ‖(fderiv ℝ f x).comp
            (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ))‖
        ≤ (|C₀| * g) * (cπ * w * ‖fderiv ℝ u ((x, t) : GraphSpace n m H T)‖)
          + cπ * w * (|C₁| * g) := add_le_add t1 t2
      _ = g * w * (cπ * (|C₀| * ‖fderiv ℝ u ((x, t) : GraphSpace n m H T)‖ + |C₁|)) := by
          ring

theorem testFunctional_apply (K : Finset (Fin m)) (I : Finset (PosDir n H T))
    (η : Grassmann (GraphDir n m H T)) :
    testFunctional K I η
      = Grassmann.coeff K (fibreMap n m H T (posEmbed (Grassmann.monomial I) * η)) := rfl

/-- The integrand of a coefficient of the integral of test data, expanded in the coefficients
of the test form. -/
theorem Graph.coeff_fibreMap_test_eq_sum (G : Graph (n + 1) m)
    (a : Form (Fin n → Space H T) (PosDir n H T)) (K : Finset (Fin m))
    (p : GraphSpace n m H T) :
    Grassmann.coeff K (fibreMap n m H T (posEmbed (a p.1) * G.anchoredForm 0 0 p))
      = ∑ I, (Form.coeff I a p.1 * G.anchoredWeight 0 0 p)
          * testFunctional K I (G.anchoredForms p) := by
  have hsum : (posEmbed (a p.1) : Grassmann (GraphDir n m H T))
      = ∑ I, Form.coeff I a p.1 • posEmbed (Grassmann.monomial I) := by
    conv_lhs => rw [Form.eq_sum_coeff a p.1]
    rw [map_sum]
    exact Finset.sum_congr rfl fun I _ => map_smul _ _ _
  have hterm : ∀ I : Finset (PosDir n H T),
      Grassmann.coeff K (fibreMap n m H T
          ((Form.coeff I a p.1 • posEmbed (Grassmann.monomial I)) * G.anchoredForm 0 0 p))
        = (Form.coeff I a p.1 * G.anchoredWeight 0 0 p)
          * testFunctional K I (G.anchoredForms p) := by
    intro I
    rw [testFunctional_apply, G.anchoredForm_eq_smul, smul_mul_smul_comm]
    simp only [map_smul, smul_eq_mul]
  rw [hsum, Finset.sum_mul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => hterm I

/-- The integrand of a coefficient of the integral of test data has Gaussian bounds, with its
derivative, uniformly over compact sets of positive Schwinger times. -/
theorem Graph.gauss1_wA (G : Graph (n + 1) m) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (K : Finset (Fin m)) (q : Fin k → Fin m × Fin H) :
    Gauss1 (posTimes m) (fun p : GraphSpace n m H T => G.zFactor q p
      * Grassmann.coeff K (fibreMap n m H T (posEmbed (a p.1) * G.anchoredForm 0 0 p))) := by
  have hterm : ∀ I : Finset (PosDir n H T), Gauss1 (posTimes m)
      (fun p : GraphSpace n m H T => (Form.coeff I a p.1 * G.anchoredWeight 0 0 p)
        * (G.zFactor q p * testFunctional K I (G.anchoredForms p))) := fun I =>
    (G.gauss1_envelope_weight A hGA hτ (ha I)).mul_poly1
      ((G.poly1_zFactor q).mul
        ((G.polyCoeff_anchoredForms (H := H) (T := T)).linear_apply (testFunctional K I)))
  have hfun : (fun p : GraphSpace n m H T => G.zFactor q p
        * Grassmann.coeff K (fibreMap n m H T (posEmbed (a p.1) * G.anchoredForm 0 0 p)))
      = fun p => ∑ I ∈ (Finset.univ : Finset (Finset (PosDir n H T))),
        (Form.coeff I a p.1 * G.anchoredWeight 0 0 p)
          * (G.zFactor q p * testFunctional K I (G.anchoredForms p)) := by
    funext p
    rw [G.coeff_fibreMap_test_eq_sum a K p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  rw [hfun]
  exact Gauss1.sum _ _ fun I _ => hterm I

/-- **The coefficients of the integral of test data are continuous where all Schwinger times
are positive.** -/
theorem Graph.continuousAt_coeff_wA (G : Graph (n + 1) m) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (K : Finset (Fin m)) (q : Fin k → Fin m × Fin H) {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e) :
    ContinuousAt (fun t => Grassmann.coeff K (G.wA a q t)) t₀ := by
  have hg := G.gauss1_wA A hGA hτ ha K q
  have hd := (hg.fibreDominated (μ := volume) isOpen_posTimes ht₀).hasFDerivAt_integral
  have hfun : (fun t => Grassmann.coeff K (G.wA a q t))
      = fun t => ∫ x : Fin n → Space H T, (fun p : GraphSpace n m H T => G.zFactor q p
          * Grassmann.coeff K (fibreMap n m H T
            (posEmbed (a p.1) * G.anchoredForm 0 0 p))) (x, t) := by
    funext t
    exact G.coeff_wA_eq_integral a q t K
  rw [hfun]
  exact hd.continuousAt

end HTProof
