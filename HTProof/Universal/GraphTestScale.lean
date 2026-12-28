module

public import HTProof.Universal.GraphTestBox
public import HTProof.Universal.GraphScaling

/-!
# The integral of test data under a rescaling of positions and Schwinger times

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(a,b). No field appears here.

The graph has its last vertex at the origin. Under `x ↦ r x`, `t ↦ r² t` the propagators are
homogeneous, so the integral of a test form `a` at the times `r² t` is the integral of the
pullback of `a` under `x ↦ r x` at the times `t`, times a power of `r`.

* `rescaleForm`: the pullback of a form on the positions under `x ↦ r x`.
* `Graph.wA_scale`, `Graph.coeff_wA_scale`, `Graph.coeff_univ_wA_scale`: the identity, for
  forms and for their coefficients.
* `enveloped_rescaleForm`: the pullback of a form with a Gaussian envelope has the Gaussian
  envelope with times divided by `r²`.
* `Graph.cube_bound_wA_le`: the bound of `Graph.cube_bound_wA` on the cube `(0, Λ]^(m+1)`, for
  every `Λ > 0`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m mA H T k : ℕ}

/-- The pullback of a form on the positions under `x ↦ r x`. -/
noncomputable def rescaleForm (r : ℝ) (a : Form (Fin n → Space H T) (PosDir n H T)) :
    Form (Fin n → Space H T) (PosDir n H T) :=
  fun x => Grassmann.dilate (r : ℂ) (a (r • x))

theorem coeff_rescaleForm (r : ℝ) (a : Form (Fin n → Space H T) (PosDir n H T))
    (I : Finset (PosDir n H T)) (x : Fin n → Space H T) :
    Form.coeff I (rescaleForm r a) x = (r : ℂ) ^ I.card * Form.coeff I a (r • x) := by
  simp only [Form.coeff, rescaleForm, Grassmann.coeff_dilate]

/-- The scaling of the generators, on the forms on the positions: the dilation by `1 / r`. -/
theorem scale_scaleInv_posEmbed (r : ℝ) (x : Grassmann (PosDir n H T)) :
    Grassmann.scale (scaleInv r) (posEmbed (m := m) x)
      = posEmbed (Grassmann.dilate ((r : ℂ)⁻¹) x) := by
  have h : (Grassmann.scale (scaleInv r)).comp (posEmbed (n := n) (m := m) (H := H) (T := T))
      = (posEmbed (n := n) (m := m) (H := H) (T := T)).comp
        (Grassmann.dilate ((r : ℂ)⁻¹)) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Grassmann.dilate_ι, map_smul, posEmbed, ExteriorAlgebra.map_apply_ι, Grassmann.scale_ι]
    rw [← (ExteriorAlgebra.ι ℂ).map_smul]
    congr 1
    funext j
    revert j
    refine Lex.rec ?_
    rintro (p | e)
    · simp [scaleInv, scaleFactor]
    · simp
  exact DFunLike.congr_fun h x

/-- The factor of a word at the scaled point. -/
theorem Graph.zFactor_scaleG (G : Graph (n + 1) m) (q : Fin k → Fin m × Fin H) {r : ℝ}
    (hr : r ≠ 0) (p : GraphSpace n m H T) :
    G.zFactor q (scaleG r p) = ((r : ℂ)⁻¹) ^ k * G.zFactor q p := by
  have hy : ∀ i : Fin k, -yCoord (q i).2 (G.anchoredEdgeMap (q i).1 (scaleG r p))
      = (r : ℂ)⁻¹ * -yCoord (q i).2 (G.anchoredEdgeMap (q i).1 p) := fun i => by
    have h1 : G.anchoredEdgeMap (q i).1 (scaleG r p) = scaleST r (G.anchoredEdgeMap (q i).1 p) :=
      DFunLike.congr_fun (G.anchoredEdgeMap_comp_scaleG (q i).1 r) p
    rw [h1, yCoord_scaleST hr]
    ring
  simp only [Graph.zFactor, hy, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- **The integral of test data at dilated times.** The integral of `a` at the times `r² t` is
the integral of the pullback of `a` under `x ↦ r x` at the times `t`, with the `dt` divided by
`r²`, times a power of `r`. -/
theorem Graph.wA_scale (G : Graph (n + 1) m) (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin m × Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) {r : ℝ} (hr : 0 < r) :
    (((|(r ^ Module.finrank ℝ (Fin n → Space H T))⁻¹| : ℝ)) : ℂ) • G.wA a q (r ^ 2 • t)
      = (((r : ℂ)⁻¹) ^ k * ((r : ℂ)⁻¹) ^ (H * m) * ((r : ℂ)⁻¹) ^ ((H + T) * n))
        • Grassmann.dilate (((r : ℂ)⁻¹) ^ 2) (G.wA (rescaleForm r a) q t) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h1 : G.wA a q (r ^ 2 • t) = Grassmann.integral volume fun x : Fin n → Space H T =>
      G.zFactor q (x, r ^ 2 • t)
        • fibreMap n m H T (posEmbed (a x) * G.anchoredForm 0 0 (x, r ^ 2 • t)) := by
    rw [Graph.wA, fibreIntegral_eq_fibre]
    simp only [Form.fibre, map_smul]
  have h2 : G.wA (rescaleForm r a) q t
      = Grassmann.integral volume fun x : Fin n → Space H T =>
        G.zFactor q (x, t)
          • fibreMap n m H T (posEmbed (rescaleForm r a x) * G.anchoredForm 0 0 (x, t)) := by
    rw [Graph.wA, fibreIntegral_eq_fibre]
    simp only [Form.fibre, map_smul]
  have h3 : (fun x : Fin n → Space H T => G.zFactor q (r • x, r ^ 2 • t)
        • fibreMap n m H T (posEmbed (a (r • x)) * G.anchoredForm 0 0 (r • x, r ^ 2 • t)))
      = fun x => (((r : ℂ)⁻¹) ^ k * ((r : ℂ)⁻¹) ^ (H * m) * ((r : ℂ)⁻¹) ^ ((H + T) * n))
          • Grassmann.dilate (((r : ℂ)⁻¹) ^ 2)
              (G.zFactor q (x, t)
                • fibreMap n m H T
                    (posEmbed (rescaleForm r a x) * G.anchoredForm 0 0 (x, t))) := by
    funext x
    have h4 := G.anchoredForm_scaleG hr (0 : Fin n → Fin H → ℂ) (0 : Fin m → Fin H → ℂ)
      (p := (x, t)) ht
    rw [scaleG_apply, smul_zero, smul_zero] at h4
    have h5 := G.zFactor_scaleG q hr.ne' (x, t)
    rw [scaleG_apply] at h5
    have h6 : posEmbed (m := m) (a (r • x))
        = Grassmann.scale (scaleInv r) (posEmbed (rescaleForm r a x)) := by
      rw [scale_scaleInv_posEmbed, rescaleForm,
        Grassmann.dilate_dilate_of_mul_eq_one (inv_mul_cancel₀ hr')]
    rw [h4, h5, h6, mul_smul_comm, ← map_mul, map_smul (fibreMap n m H T), fibreMap_scale,
      map_smul (Grassmann.dilate (((r : ℂ)⁻¹) ^ 2))]
    simp only [smul_smul]
    congr 1
    ring
  rw [h1, ← Grassmann.integral_comp_smul volume (fun x : Fin n → Space H T =>
      G.zFactor q (x, r ^ 2 • t)
        • fibreMap n m H T (posEmbed (a x) * G.anchoredForm 0 0 (x, r ^ 2 • t))) r, h3,
    Grassmann.integral_const_smul, Grassmann.integral_dilate, h2]

/-- **A coefficient at dilated times.** -/
theorem Graph.coeff_wA_scale (G : Graph (n + 1) m)
    (a : Form (Fin n → Space H T) (PosDir n H T)) (q : Fin k → Fin m × Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) {r : ℝ} (hr : 0 < r) (K : Finset (Fin m)) :
    Grassmann.coeff K (G.wA a q (r ^ 2 • t))
      = ((r : ℂ) ^ (H * n) * ((r : ℂ)⁻¹) ^ (k + H * m + 2 * K.card))
        * Grassmann.coeff K (G.wA (rescaleForm r a) q t) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hN : Module.finrank ℝ (Fin n → Space H T) = n * (2 * H + T) := by
    rw [Module.finrank_pi_fintype]
    simp only [finrank_space, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have h := congrArg (Grassmann.coeff K) (G.wA_scale a q ht hr)
  rw [map_smul, map_smul, Grassmann.coeff_dilate, smul_eq_mul, smul_eq_mul, hN,
    abs_of_pos (inv_pos.mpr (pow_pos hr _))] at h
  push_cast at h
  have hne : (r : ℂ) ^ (n * (2 * H + T)) ≠ 0 := pow_ne_zero _ hr'
  rw [inv_mul_eq_iff_eq_mul₀ hne] at h
  rw [h]
  simp only [inv_pow]
  field_simp
  ring

/-- **The coefficient of all the `dt` at dilated times.** -/
theorem Graph.coeff_univ_wA_scale (G : Graph (n + 1) m)
    (a : Form (Fin n → Space H T) (PosDir n H T)) (q : Fin k → Fin m × Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) {r : ℝ} (hr : 0 < r) :
    Grassmann.coeff Finset.univ (G.wA a q (r ^ 2 • t))
      = ((r : ℂ) ^ (H * n) * ((r : ℂ)⁻¹) ^ (k + H * m + 2 * m))
        * Grassmann.coeff Finset.univ (G.wA (rescaleForm r a) q t) := by
  have h := G.coeff_wA_scale a q ht hr Finset.univ
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- The quadratic form of a graph at rescaled positions. -/
theorem Graph.quad_smul {M : ℕ} (A : Graph (n + 1) M) (r : ℝ) (x : Fin n → Space H T)
    (τ : Fin M → ℝ) : A.quad (r • x) τ = r ^ 2 * A.quad x τ := by
  simp only [Graph.quad, map_smul, Pi.smul_apply, Space.esq_smul, Finset.mul_sum,
    mul_div_assoc]

/-- The pullback under `x ↦ r x` of a form with a Gaussian envelope has the Gaussian envelope
with the times divided by `r²`. -/
theorem enveloped_rescaleForm (A : Graph (n + 1) mA) {τ : Fin mA → ℝ}
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a)) (r : ℝ) (I : Finset (PosDir n H T)) :
    Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x fun b => (r ^ 2)⁻¹ * τ b))
      (Form.coeff I (rescaleForm r a)) := by
  have h := ((ha I).comp_smul r).const_mul ((r : ℂ) ^ I.card)
  have hg : (fun x : Fin n → Space H T => Real.exp (-A.quad (r • x) τ))
      = fun x => Real.exp (-A.quad x fun b => (r ^ 2)⁻¹ * τ b) := by
    funext x
    rw [A.quad_smul, A.quad_const_mul, div_inv_eq_mul, mul_comm]
  have hf : Form.coeff I (rescaleForm r a)
      = fun x => (r : ℂ) ^ I.card * Form.coeff I a (r • x) :=
    funext (coeff_rescaleForm r a I)
  rw [hf, ← hg]
  exact h

/-- **The bound on the cube `(0, Λ]^(m+1)`.** With the last vertex at the origin, a Gaussian
envelope along auxiliary edges which with the graph are connected, and `τ(Γ[S]) ≥ 0` for every
set `S` of at least two vertices: the coefficient of all the `dt`, times the product of the
times, is at most a constant times `√t_e` for every edge `e`, where all the times are at most
`Λ`. -/
theorem Graph.cube_bound_wA_le (G : Graph (n + 1) (m + 1)) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (q : Fin k → Fin (m + 1) × Fin H) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin (m + 1) → ℝ, (∀ e, 0 < t e) → (∀ e, t e ≤ Λ) →
      ∀ e₁ : Fin (m + 1),
        ‖Grassmann.coeff Finset.univ (G.wA a q t)‖ * ∏ e, t e ≤ C * Real.sqrt (t e₁) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt Λ := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.mpr hΛ
  have hr2 : r ^ 2 = Λ := by
    rw [hr]
    exact Real.sq_sqrt hΛ.le
  have hr2pos : 0 < r ^ 2 := pow_pos hr0 2
  obtain ⟨C, hC0, hC⟩ := G.cube_bound_wA A hGA (τ := fun b => (r ^ 2)⁻¹ * τ b)
    (fun b => mul_pos (inv_pos.mpr hr2pos) (hτ b)) (enveloped_rescaleForm A ha r) hL q
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = ‖(r : ℂ) ^ (H * n) * ((r : ℂ)⁻¹) ^ (k + H * (m + 1) + 2 * (m + 1))‖ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact norm_nonneg _
  refine ⟨κ * (r ^ 2) ^ (m + 1) * C * r⁻¹,
    mul_nonneg (mul_nonneg (mul_nonneg hκ0 (pow_nonneg hr2pos.le _)) hC0)
      (inv_nonneg.mpr hr0.le), fun t ht htΛ e₁ => ?_⟩
  obtain ⟨t', ht'⟩ : ∃ t' : Fin (m + 1) → ℝ, t' = (r ^ 2)⁻¹ • t := ⟨_, rfl⟩
  have htt : t = r ^ 2 • t' := by
    rw [ht', smul_smul, mul_inv_cancel₀ hr2pos.ne', one_smul]
  have ht'pos : ∀ e, 0 < t' e := fun e => by
    rw [ht']
    exact mul_pos (inv_pos.mpr hr2pos) (ht e)
  have ht'le : ∀ e, t' e ≤ 1 := fun e => by
    rw [ht', Pi.smul_apply, smul_eq_mul, hr2, inv_mul_le_iff₀ hΛ, mul_one]
    exact htΛ e
  have hprod : ∏ e, t e = (r ^ 2) ^ (m + 1) * ∏ e, t' e := by
    rw [htt]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hsqrt : Real.sqrt (t' e₁) = r⁻¹ * Real.sqrt (t e₁) := by
    rw [htt, Pi.smul_apply, smul_eq_mul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le,
      ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
  have hnorm : ‖Grassmann.coeff Finset.univ (G.wA a q t)‖
      = κ * ‖Grassmann.coeff Finset.univ (G.wA (rescaleForm r a) q t')‖ := by
    rw [htt, G.coeff_univ_wA_scale a q ht'pos hr0, norm_mul, hκ]
  calc ‖Grassmann.coeff Finset.univ (G.wA a q t)‖ * ∏ e, t e
      = κ * (r ^ 2) ^ (m + 1)
        * (‖Grassmann.coeff Finset.univ (G.wA (rescaleForm r a) q t')‖ * ∏ e, t' e) := by
        rw [hnorm, hprod]
        ring
    _ ≤ κ * (r ^ 2) ^ (m + 1) * (C * Real.sqrt (t' e₁)) :=
        mul_le_mul_of_nonneg_left (hC t' ht'pos ht'le e₁)
          (mul_nonneg hκ0 (pow_nonneg hr2pos.le _))
    _ = κ * (r ^ 2) ^ (m + 1) * C * r⁻¹ * Real.sqrt (t e₁) := by
        rw [hsqrt]
        ring

end HTProof
