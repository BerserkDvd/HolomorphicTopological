module

public import HTProof.Universal.GraphTree

/-!
# The Gaussian of a graph and its integral

Layer U of `SPEC.md`, section 3.3; a step towards statement U6. No field appears here.

`Graph.quad x t = ∑_e |x_e|² / t_e`, with the Euclidean square of the difference of the
positions along each edge. The weight of the graph integrand without momenta and shifts has
modulus `π^(-T m / 2) exp(-Graph.quad)` (`Graph.norm_anchoredWeight_zero`), and the functions
`s` along the edges are bounded by the square root of `Graph.quad`.

`Graph.exists_integral_exp_quad_le`: for a connected graph, the integral of
`exp(-Graph.quad / 2)` over the positions is at most a constant times the product over the
edges of the greedy spanning tree of `√t_e^(2 H + T)`. The proof drops the other edges and
changes variables to the differences along the tree edges.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The Euclidean square of a point of spacetime. -/
noncomputable def Space.esq (ξ : Space H T) : ℝ := ∑ a, ‖ξ.1 a‖ ^ 2 + ∑ b, ξ.2 b ^ 2

theorem Space.esq_nonneg (ξ : Space H T) : 0 ≤ Space.esq ξ :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem Space.norm_sq_le_esq (ξ : Space H T) : ‖ξ‖ ^ 2 ≤ Space.esq ξ := by
  have h := Space.norm_sq_le ξ
  simpa [Space.esq, Real.norm_eq_abs, sq_abs] using h

theorem Space.esq_smul (r : ℝ) (ξ : Space H T) : Space.esq (r • ξ) = r ^ 2 * Space.esq ξ := by
  simp only [Space.esq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    smul_eq_mul, mul_pow, sq_abs, Finset.mul_sum, mul_add]

theorem Space.continuous_esq : Continuous (Space.esq : Space H T → ℝ) := by
  unfold Space.esq
  fun_prop

/-- The quadratic form of a graph: `∑_e |x_e|² / t_e`. -/
noncomputable def Graph.quad (G : Graph (n + 1) m) (x : Fin n → Space H T) (t : Fin m → ℝ) :
    ℝ :=
  ∑ e, Space.esq (G.anchoredDiff x e) / t e

theorem Graph.quad_nonneg (G : Graph (n + 1) m) (x : Fin n → Space H T) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) : 0 ≤ G.quad x t :=
  Finset.sum_nonneg fun e _ => div_nonneg (Space.esq_nonneg _) (ht e).le

/-- The exponent of the weight without momenta and shifts is minus the quadratic form. -/
theorem Graph.anchoredExponent_zero (G : Graph (n + 1) m) (x : Fin n → Space H T)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    G.anchoredExponent 0 0 ((x, t) : GraphSpace n m H T) = ((-G.quad x t : ℝ) : ℂ) := by
  have hs : ∀ (e : Fin m) (b : Fin T),
      sCoord b (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T)) ^ 2
        = (((G.anchoredDiff x e).2 b ^ 2 / t e : ℝ) : ℂ) := by
    intro e b
    simp only [sCoord]
    rw [← Complex.ofReal_pow]
    congr 1
    change ((G.anchoredDiff x e).2 b / Real.sqrt (t e)) ^ 2 = _
    rw [div_pow, Real.sq_sqrt (ht e).le]
  have hy : ∀ (e : Fin m) (a : Fin H),
      (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T)).1.1 a
          * yCoord a (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T))
        = ((‖(G.anchoredDiff x e).1 a‖ ^ 2 / t e : ℝ) : ℂ) := by
    intro e a
    simp only [yCoord]
    change (G.anchoredDiff x e).1 a * ((starRingEnd ℂ) ((G.anchoredDiff x e).1 a) / (t e : ℂ)) = _
    rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hquad : G.quad x t = ∑ e, (∑ b, (G.anchoredDiff x e).2 b ^ 2 / t e
      + ∑ a, ‖(G.anchoredDiff x e).1 a‖ ^ 2 / t e) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Space.esq, add_div, Finset.sum_div]
    ring
  simp only [Graph.anchoredExponent, exponentSum, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero, hs, hy]
  rw [hquad]
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- The modulus of the weight without momenta and shifts. -/
theorem Graph.norm_anchoredWeight_zero (G : Graph (n + 1) m) (x : Fin n → Space H T)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖
      = (Real.pi ^ (-(T : ℝ) / 2)) ^ m * Real.exp (-G.quad x t) := by
  have hπ : 0 ≤ Real.pi ^ (-(T : ℝ) / 2) := Real.rpow_nonneg Real.pi_pos.le _
  rw [G.anchoredWeight_eq, G.anchoredExponent_zero x ht, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hπ, Complex.norm_exp, Complex.ofReal_re]

/-- The functions `s` along the edges are bounded by the square root of the quadratic form. -/
theorem Graph.norm_sCoord_le_sqrt_quad (G : Graph (n + 1) m) (e : Fin m) (b : Fin T)
    (x : Fin n → Space H T) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    ‖sCoord b (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T))‖ ≤ Real.sqrt (G.quad x t) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ‖sCoord b (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T))‖ ^ 2
      = (G.anchoredDiff x e).2 b ^ 2 / t e := by
    simp only [sCoord]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    change ((G.anchoredDiff x e).2 b / Real.sqrt (t e)) ^ 2 = _
    rw [div_pow, Real.sq_sqrt (ht e).le]
  rw [h1]
  have h2 : (G.anchoredDiff x e).2 b ^ 2 ≤ Space.esq (G.anchoredDiff x e) := by
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact Finset.single_le_sum (f := fun b => (G.anchoredDiff x e).2 b ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  calc (G.anchoredDiff x e).2 b ^ 2 / t e ≤ Space.esq (G.anchoredDiff x e) / t e :=
        div_le_div_of_nonneg_right h2 (ht e).le
    _ ≤ G.quad x t :=
        Finset.single_le_sum (f := fun e => Space.esq (G.anchoredDiff x e) / t e)
          (fun e _ => div_nonneg (Space.esq_nonneg _) (ht e).le) (Finset.mem_univ e)

/-- The Gaussian `exp(-|ξ|² / (2 t))` is integrable on spacetime. -/
theorem integrable_exp_esq {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : Space H T => Real.exp (-(Space.esq ξ) / (2 * t))) volume := by
  have hc : 0 < 1 / (2 * t) := by positivity
  refine (integrable_exp_norm (volume : Measure (Space H T)) 0 hc).mono'
    ((Real.continuous_exp.comp ((Space.continuous_esq.neg).div_const _)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have h := Space.norm_sq_le_esq ξ
  have h2 : 1 / (2 * t) * ‖ξ‖ ^ 2 ≤ 1 / (2 * t) * Space.esq ξ :=
    mul_le_mul_of_nonneg_left h hc.le
  have h3 : -(Space.esq ξ) / (2 * t) = -(1 / (2 * t) * Space.esq ξ) := by ring
  rw [h3]
  linarith

/-- The integral of the Gaussian `exp(-|ξ|² / (2 t))` scales as `√t ^ (2 H + T)`. -/
theorem integral_exp_esq {t : ℝ} (ht : 0 < t) :
    ∫ ξ : Space H T, Real.exp (-(Space.esq ξ) / (2 * t))
      = Real.sqrt t ^ (2 * H + T) * ∫ ξ : Space H T, Real.exp (-(Space.esq ξ) / 2) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h := Measure.integral_comp_smul (volume : Measure (Space H T))
    (fun ξ : Space H T => Real.exp (-(Space.esq ξ) / 2)) (Real.sqrt t)⁻¹
  have hfun : (fun ξ : Space H T => Real.exp (-(Space.esq ((Real.sqrt t)⁻¹ • ξ)) / 2))
      = fun ξ => Real.exp (-(Space.esq ξ) / (2 * t)) := by
    funext ξ
    rw [Space.esq_smul, inv_pow, Real.sq_sqrt ht.le]
    congr 1
    field_simp
  rw [hfun, finrank_space] at h
  rw [h, smul_eq_mul, inv_pow, inv_inv, abs_of_pos (pow_pos hs _)]

theorem Graph.continuous_quad (G : Graph (n + 1) m) (t : Fin m → ℝ) :
    Continuous fun x : Fin n → Space H T => G.quad x t := by
  unfold Graph.quad
  refine continuous_finsetSum _ fun e _ => ?_
  exact (Space.continuous_esq.comp
    ((continuous_apply e).comp (G.anchoredDiff (H := H) (T := T)).continuous)).div_const _

/-- **The Gaussian integral of a connected graph.** The integral of `exp(-Q / 2)` over the
positions, with `Q` the quadratic form of the graph, is at most a constant, which depends on
the graph only, times the product over the edges of the greedy spanning tree of
`√t_e ^ (2 H + T)`. -/
theorem Graph.exists_integral_exp_quad_le (G : Graph (n + 1) m) (hG : G.Connected) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin m → ℝ, (∀ e, 0 < t e) →
      Integrable (fun x : Fin n → Space H T => Real.exp (-(G.quad x t) / 2)) volume ∧
      ∫ x : Fin n → Space H T, Real.exp (-(G.quad x t) / 2)
        ≤ C * ∏ k ∈ G.tree, Real.sqrt (t k) ^ (2 * H + T) := by
  classical
  obtain ⟨e⟩ : Nonempty (G.tree ≃ Fin n) :=
    ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, G.card_tree hG])⟩
  -- the differences along the tree edges as new variables
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T),
      ∀ x i, Φ x i = G.anchoredDiff x (e.symm i) :=
    ⟨LinearMap.pi fun i => (LinearMap.proj ((e.symm i : G.tree) : Fin m) :
        (Fin m → Space H T) →ₗ[ℝ] Space H T)
      ∘ₗ (G.anchoredDiff (H := H) (T := T)).toLinearMap, fun _ _ => rfl⟩
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine G.anchoredDiff_injective hG ?_
    rw [map_zero]
    funext e'
    refine G.anchoredDiff_eq_zero_of_tree x (fun k hk => ?_) e'
    have h := congrFun hx (e ⟨k, hk⟩)
    rw [hΦ, Equiv.symm_apply_apply] at h
    exact h
  obtain ⟨Φe, hΦe⟩ : ∃ Φe : (Fin n → Space H T) ≃ₗ[ℝ] (Fin n → Space H T), ∀ x, Φe x = Φ x :=
    ⟨LinearEquiv.ofInjectiveEndo Φ hinj, fun _ => rfl⟩
  obtain ⟨cX, hcX⟩ : ∃ cX : ℝ, cX = ∫ ξ : Space H T, Real.exp (-(Space.esq ξ) / 2) := ⟨_, rfl⟩
  have hcX0 : 0 ≤ cX := by
    rw [hcX]
    exact integral_nonneg fun ξ => (Real.exp_pos _).le
  refine ⟨|(LinearMap.det (Φe : (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T)))⁻¹| * cX ^ n,
    mul_nonneg (abs_nonneg _) (pow_nonneg hcX0 n), fun t ht => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → Space H T) → ℝ, g = fun ξ =>
      ∏ i, Real.exp (-(Space.esq (ξ i)) / (2 * t (e.symm i))) := ⟨_, rfl⟩
  have hg_int : Integrable g volume := by
    rw [hg]
    exact Integrable.fintype_prod (f := fun (i : Fin n) (ξ : Space H T) =>
      Real.exp (-(Space.esq ξ) / (2 * t (e.symm i)))) fun i => integrable_exp_esq (ht _)
  have hg_val : ∫ ξ, g ξ = ∏ i : Fin n, ∫ ξ : Space H T,
      Real.exp (-(Space.esq ξ) / (2 * t (e.symm i))) := by
    rw [hg]
    exact integral_fintype_prod_volume_eq_prod (fun (i : Fin n) (ξ : Space H T) =>
      Real.exp (-(Space.esq ξ) / (2 * t (e.symm i))))
  -- reindexing from the tree to `Fin n`
  have hreidx_sum : ∀ F : Fin m → ℝ, ∑ i : Fin n, F (e.symm i) = ∑ k ∈ G.tree, F k := by
    intro F
    rw [← Finset.sum_coe_sort G.tree F]
    exact Equiv.sum_comp e.symm fun k : G.tree => F k
  have hreidx_prod : ∀ F : Fin m → ℝ, ∏ i : Fin n, F (e.symm i) = ∏ k ∈ G.tree, F k := by
    intro F
    rw [← Finset.prod_coe_sort G.tree F]
    exact Equiv.prod_comp e.symm fun k : G.tree => F k
  have hle : ∀ x : Fin n → Space H T, Real.exp (-(G.quad x t) / 2) ≤ g (Φe x) := by
    intro x
    have h1 : g (Φe x) = Real.exp (∑ i : Fin n,
        -(Space.esq (G.anchoredDiff x (e.symm i))) / (2 * t (e.symm i))) := by
      rw [hg, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hΦe, hΦ]
    rw [h1]
    refine Real.exp_le_exp.mpr ?_
    have h2 : ∑ i : Fin n, -(Space.esq (G.anchoredDiff x (e.symm i))) / (2 * t (e.symm i))
        = -(∑ k ∈ G.tree, Space.esq (G.anchoredDiff x k) / t k) / 2 := by
      rw [hreidx_sum fun k => -(Space.esq (G.anchoredDiff x k)) / (2 * t k), neg_div,
        Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := (ht k).ne'
      field_simp
    rw [h2]
    have h3 : ∑ k ∈ G.tree, Space.esq (G.anchoredDiff x k) / t k ≤ G.quad x t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
        div_nonneg (Space.esq_nonneg _) (ht k).le
    linarith
  have hcomp_int : Integrable (fun x => g (Φe x)) volume :=
    integrable_comp_linearEquiv volume Φe hg_int
  have hint : Integrable (fun x : Fin n → Space H T => Real.exp (-(G.quad x t) / 2)) volume := by
    refine hcomp_int.mono'
      (Real.continuous_exp.comp ((G.continuous_quad t).neg.div_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle x
  refine ⟨hint, ?_⟩
  calc ∫ x : Fin n → Space H T, Real.exp (-(G.quad x t) / 2)
      ≤ ∫ x, g (Φe x) := integral_mono hint hcomp_int hle
    _ = |(LinearMap.det (Φe : (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T)))⁻¹|
          * ∏ i : Fin n, ∫ ξ : Space H T, Real.exp (-(Space.esq ξ) / (2 * t (e.symm i))) := by
        rw [integral_comp_linearEquiv_det volume Φe g, smul_eq_mul, hg_val]
    _ = |(LinearMap.det (Φe : (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T)))⁻¹| * cX ^ n
          * ∏ k ∈ G.tree, Real.sqrt (t k) ^ (2 * H + T) := by
        have h4 : ∀ i : Fin n, ∫ ξ : Space H T, Real.exp (-(Space.esq ξ) / (2 * t (e.symm i)))
            = Real.sqrt (t (e.symm i)) ^ (2 * H + T) * cX := fun i => by
          rw [integral_exp_esq (ht _), hcX]
        simp only [h4]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          hreidx_prod fun k => Real.sqrt (t k) ^ (2 * H + T)]
        ring

end HTProof
