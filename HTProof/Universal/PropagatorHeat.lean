module

public import HTProof.Universal.Propagator
public import HTProof.Analysis.Berezin
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The heat kernel part of the mixed propagator

Layer U. Statement U0(b) of `SPEC.md`, section 1, is proved here as `HTProof.u0b`.

The form `K_t` of the decomposition `𝒫 = K_t + dt ∧ p_t` is computed: it is the weight times
`t^(-H) (√t)^(-T)` times the ordered product of the generators of spacetime. Its density is a
product of Gaussians, whose integral over spacetime is `π^H`. For the limit `t → 0` the position
is rescaled by `√t` and the dominated convergence theorem is applied.
-/

@[expose] public section

namespace HTProof

open Complex

variable {H T : ℕ}

/-- The list of the generators of spacetime has no repetition. -/
theorem spaceList_nodup : (Dir.spaceList : List (Dir H T)).Nodup := by
  unfold Dir.spaceList
  rw [List.nodup_append]
  refine ⟨List.nodup_ofFn.mpr ?_, List.nodup_ofFn.mpr ?_, ?_⟩
  · intro a a' h
    simpa [Dir.bar] using h
  · intro b b' h
    simpa [Dir.real] using h
  · intro u hu v hv
    rw [List.mem_ofFn] at hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    simp [Dir.bar, Dir.real]

/-- The form `K_t`: the weight times `t^(-H) (√t)^(-T)` times the ordered product of the
generators of spacetime. -/
theorem propagatorK_eq (p : SpaceTime H T) :
    propagatorK p
      = (propagatorWeight p * ((p.2 : ℂ)⁻¹) ^ H * (((Real.sqrt p.2)⁻¹ : ℝ) : ℂ) ^ T)
        • ((Dir.spaceList : List (Dir H T)).map Grassmann.θ).prod := by
  have hy := Grassmann.sub_θ_mul_contract_prod (Dir.time : Dir H T) (fun a : Fin H => Dir.bar a)
    (by intro a; simp [Dir.bar, Dir.time]) (fun _ => (p.2 : ℂ)⁻¹)
    (fun a => (starRingEnd ℂ) (p.1.1 a) / (p.2 : ℂ) ^ 2) ((List.ofFn fun b => ds b p).prod)
  have hs := Grassmann.sub_θ_mul_contract_prod (Dir.time : Dir H T) (fun b : Fin T => Dir.real b)
    (by intro b; simp [Dir.real, Dir.time]) (fun _ => (((Real.sqrt p.2)⁻¹ : ℝ) : ℂ))
    (fun b => ((p.1.2 b / (2 * p.2 * Real.sqrt p.2) : ℝ) : ℂ)) (1 : Grassmann (Dir H T))
  simp only [mul_one, Grassmann.contract_one, mul_zero, sub_zero] at hs
  have hy' : (List.ofFn fun a => dy a p).prod * (List.ofFn fun b => ds b p).prod
      - Grassmann.θ Dir.time * Grassmann.contract Dir.time
          ((List.ofFn fun a => dy a p).prod * (List.ofFn fun b => ds b p).prod)
      = (List.ofFn fun a : Fin H => (p.2 : ℂ)⁻¹ • Grassmann.θ (Dir.bar a)).prod
        * (List.ofFn fun b : Fin T =>
            (((Real.sqrt p.2)⁻¹ : ℝ) : ℂ) • Grassmann.θ (Dir.real b)).prod := by
    have hds : (List.ofFn fun b => ds b p).prod
        - Grassmann.θ Dir.time * Grassmann.contract Dir.time (List.ofFn fun b => ds b p).prod
        = (List.ofFn fun b : Fin T =>
            (((Real.sqrt p.2)⁻¹ : ℝ) : ℂ) • Grassmann.θ (Dir.real b)).prod := hs
    rw [← hds]
    exact hy
  simp only [propagatorK, propagatorP, propagator]
  rw [map_smul, mul_smul_comm, ← smul_sub, hy', Grassmann.prod_ofFn_smul, Grassmann.prod_ofFn_smul,
    smul_mul_smul_comm, smul_smul]
  congr 1
  · ring
  · simp [Dir.spaceList, List.map_append, List.prod_append, List.map_ofFn, Function.comp_def]

/-- The density of `K_t`. -/
theorem heatDensity_eq (t : ℝ) (x : Space H T) :
    heatDensity t x
      = propagatorWeight (x, t) * ((t : ℂ)⁻¹) ^ H * (((Real.sqrt t)⁻¹ : ℝ) : ℂ) ^ T := by
  rw [heatDensity, propagatorK_eq, map_smul, map_smul,
    Grassmann.berezin_prod_θ _ spaceList_nodup, Grassmann.scalar_one, smul_eq_mul, mul_one]

/-- The density of `K_t` as a real function: a product of Gaussians. -/
noncomputable def heatRho (t : ℝ) (x : Space H T) : ℝ :=
  Real.pi ^ (-(T : ℝ) / 2)
    * ((∏ a, t⁻¹ * Real.exp (-t⁻¹ * ‖x.1 a‖ ^ 2))
      * ∏ b, (Real.sqrt t)⁻¹ * Real.exp (-t⁻¹ * (x.2 b) ^ 2))

/-- The density of `K_t` is real: it is the product of Gaussians `heatRho`. -/
theorem heatDensity_eq_ofReal {t : ℝ} (ht : 0 < t) (x : Space H T) :
    heatDensity t x = (heatRho t x : ℂ) := by
  have hA : ∀ b : Fin T, cexp (-(sCoord b (x, t) ^ 2))
      = ((Real.exp (-t⁻¹ * (x.2 b) ^ 2) : ℝ) : ℂ) := by
    intro b
    have h : sCoord b (x, t) ^ 2 = ((t⁻¹ * (x.2 b) ^ 2 : ℝ) : ℂ) := by
      simp only [sCoord]
      rw [← Complex.ofReal_pow]
      congr 1
      rw [div_pow, Real.sq_sqrt ht.le]
      ring
    rw [h, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    congr 2
    ring
  have hB : ∀ a : Fin H, cexp (-(x.1 a * yCoord a (x, t)))
      = ((Real.exp (-t⁻¹ * ‖x.1 a‖ ^ 2) : ℝ) : ℂ) := by
    intro a
    have h : x.1 a * yCoord a (x, t) = ((t⁻¹ * ‖x.1 a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [yCoord]
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [h, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    congr 2
    ring
  have hE : cexp (-(∑ b, sCoord b (x, t) ^ 2) - ∑ a, x.1 a * yCoord a (x, t))
      = (∏ a, ((Real.exp (-t⁻¹ * ‖x.1 a‖ ^ 2) : ℝ) : ℂ))
        * ∏ b, ((Real.exp (-t⁻¹ * (x.2 b) ^ 2) : ℝ) : ℂ) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Complex.exp_add,
      Complex.exp_sum, Complex.exp_sum, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun a _ => hB a
    · exact Finset.prod_congr rfl fun b _ => hA b
  rw [heatDensity_eq, propagatorWeight, hE]
  simp only [heatRho]
  push_cast
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
  ring

/-- The integral of the density of `K_t` over spacetime is `π^H`. -/
theorem integral_heatRho {t : ℝ} (ht : 0 < t) :
    ∫ x : Space H T, heatRho t x = Real.pi ^ H := by
  have hC : ∫ z : ℂ, t⁻¹ * Real.exp (-t⁻¹ * ‖z‖ ^ 2) = Real.pi := by
    rw [MeasureTheory.integral_const_mul,
      GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.mpr ht),
      Complex.finrank_real_complex]
    have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [h2, Real.rpow_one, div_inv_eq_mul]
    field_simp
  have hR : ∫ r : ℝ, (Real.sqrt t)⁻¹ * Real.exp (-t⁻¹ * r ^ 2) = Real.sqrt Real.pi := by
    rw [MeasureTheory.integral_const_mul, integral_gaussian, div_inv_eq_mul,
      Real.sqrt_mul Real.pi_pos.le]
    have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp
  have hπ : Real.pi ^ (-(T : ℝ) / 2) * Real.sqrt Real.pi ^ T = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_add Real.pi_pos]
    have h : -(T : ℝ) / 2 + 1 / 2 * (T : ℝ) = 0 := by ring
    rw [h, Real.rpow_zero]
  have hprod := MeasureTheory.integral_prod_mul (μ := (MeasureTheory.volume :
      MeasureTheory.Measure (Fin H → ℂ))) (ν := (MeasureTheory.volume :
      MeasureTheory.Measure (Fin T → ℝ)))
    (fun u : Fin H → ℂ => ∏ a, t⁻¹ * Real.exp (-t⁻¹ * ‖u a‖ ^ 2))
    (fun v : Fin T → ℝ => ∏ b, (Real.sqrt t)⁻¹ * Real.exp (-t⁻¹ * (v b) ^ 2))
  have h1 := MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun (_ : Fin H) (z : ℂ) => t⁻¹ * Real.exp (-t⁻¹ * ‖z‖ ^ 2))
  have h2 := MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun (_ : Fin T) (r : ℝ) => (Real.sqrt t)⁻¹ * Real.exp (-t⁻¹ * r ^ 2))
  simp only [heatRho]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.volume_eq_prod, hprod, h1, h2,
    Finset.prod_const, Finset.prod_const, hC, hR, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin]
  calc Real.pi ^ (-(T : ℝ) / 2) * (Real.pi ^ H * Real.sqrt Real.pi ^ T)
      = (Real.pi ^ (-(T : ℝ) / 2) * Real.sqrt Real.pi ^ T) * Real.pi ^ H := by ring
    _ = Real.pi ^ H := by rw [hπ, one_mul]

/-- The first half of statement U0(b): `∫_X dvol K_t = 1` for `t > 0`. -/
theorem heatIntegral_one {t : ℝ} (ht : 0 < t) :
    heatIntegral (H := H) (T := T) t (fun _ => 1) = 1 := by
  have h : (fun x : Space H T => (1 : ℂ) * heatDensity t x)
      = fun x => ((heatRho t x : ℝ) : ℂ) :=
    funext fun x => by rw [one_mul, heatDensity_eq_ofReal ht x]
  simp only [heatIntegral]
  rw [h, integral_complex_ofReal, integral_heatRho ht, ← Complex.ofReal_mul,
    Real.rpow_neg Real.pi_pos.le, Real.rpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero _ Real.pi_ne_zero)]
  simp

/-- The density of the heat kernel is not negative. -/
theorem heatRho_nonneg (t : ℝ) (ht : 0 < t) (x : Space H T) : 0 ≤ heatRho t x := by
  unfold heatRho
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  positivity

/-- The density at time one is integrable. -/
theorem integrable_heatRho_one :
    MeasureTheory.Integrable (heatRho (H := H) (T := T) 1) := by
  by_contra h
  have h0 := MeasureTheory.integral_undef h
  rw [integral_heatRho one_pos] at h0
  exact pow_ne_zero H Real.pi_ne_zero h0

/-- The density at time `t` and at time one, after rescaling the position by `√t`. -/
theorem heatRho_smul {t : ℝ} (ht : 0 < t) (u : Space H T) :
    heatRho t (Real.sqrt t • u) = (Real.sqrt t ^ (2 * H + T))⁻¹ * heatRho 1 u := by
  have hc : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h1 : ∀ a, -t⁻¹ * ‖(Real.sqrt t • u).1 a‖ ^ 2 = -‖u.1 a‖ ^ 2 := by
    intro a
    have h : (Real.sqrt t • u).1 a = Real.sqrt t • u.1 a := rfl
    rw [h, norm_smul, Real.norm_of_nonneg hc.le, mul_pow, hsq]
    field_simp
  have h2 : ∀ b, -t⁻¹ * ((Real.sqrt t • u).2 b) ^ 2 = -(u.2 b) ^ 2 := by
    intro b
    have h : (Real.sqrt t • u).2 b = Real.sqrt t * u.2 b := rfl
    rw [h, mul_pow, hsq]
    field_simp
  simp only [heatRho, h1, h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Real.sqrt_one, inv_one, one_mul, neg_mul]
  rw [pow_add, pow_mul, hsq]
  field_simp
  have h3 : (1 / t) ^ H * t ^ H = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ ht.ne', one_pow]
  have h4 : (1 / Real.sqrt t) ^ T * Real.sqrt t ^ T = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hc.ne', one_pow]
  calc (1 / t) ^ H * (1 / Real.sqrt t) ^ T * t ^ H * Real.sqrt t ^ T
      = ((1 / t) ^ H * t ^ H) * ((1 / Real.sqrt t) ^ T * Real.sqrt t ^ T) := by ring
    _ = 1 := by rw [h3, h4, one_mul]

/-- The volume of spacetime is an additive Haar measure. -/
instance : (MeasureTheory.volume : MeasureTheory.Measure (Space H T)).IsAddHaarMeasure := by
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _

/-- The real dimension of spacetime. -/
theorem finrank_space : Module.finrank ℝ (Space H T) = 2 * H + T := by
  simp [Space, Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex,
    mul_comm]

/-- The integral against `K_t` after rescaling the position by `√t`. -/
theorem integral_mul_heatRho {t : ℝ} (ht : 0 < t) (f : Space H T → ℂ) :
    ∫ x, f x * (heatRho t x : ℂ) = ∫ u, f (Real.sqrt t • u) * (heatRho 1 u : ℂ) := by
  have hc : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hpow : 0 < Real.sqrt t ^ (2 * H + T) := pow_pos hc _
  have hsc := MeasureTheory.Measure.integral_comp_smul
    (μ := (MeasureTheory.volume : MeasureTheory.Measure (Space H T)))
    (fun x => f x * (heatRho t x : ℂ)) (Real.sqrt t)
  rw [finrank_space, abs_of_pos (inv_pos.mpr hpow)] at hsc
  have hfun : (fun u : Space H T => f (Real.sqrt t • u) * (heatRho t (Real.sqrt t • u) : ℂ))
      = fun u => ((Real.sqrt t ^ (2 * H + T))⁻¹ : ℝ)
          • (f (Real.sqrt t • u) * (heatRho 1 u : ℂ)) := by
    funext u
    rw [heatRho_smul ht u]
    push_cast
    rw [Complex.real_smul]
    push_cast
    ring
  rw [hfun, MeasureTheory.integral_smul] at hsc
  exact (smul_right_injective ℂ (inv_pos.mpr hpow).ne' hsc).symm

/-- The second half of statement U0(b): `∫_X dvol K_t f → f 0` as `t → 0`, for bounded
continuous `f`. -/
theorem heatIntegral_tendsto (f : Space H T → ℂ) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    Filter.Tendsto (fun t => heatIntegral t f) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) := by
  obtain ⟨C, hC⟩ := hb
  have hint := integrable_heatRho_one (H := H) (T := T)
  -- the rescaled integrals converge
  have hlim : Filter.Tendsto
      (fun t : ℝ => ∫ u : Space H T, f (Real.sqrt t • u) * (heatRho 1 u : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u : Space H T, f 0 * (heatRho 1 u : ℂ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u => C * heatRho 1 u) ?_ ?_ (hint.const_mul C) ?_
    · refine Filter.Eventually.of_forall fun t => ?_
      exact ((hf.comp (continuous_const_smul _)).aestronglyMeasurable).mul
        hint.ofReal.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun u => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatRho_nonneg 1 one_pos u)]
      exact mul_le_mul_of_nonneg_right (hC _) (heatRho_nonneg 1 one_pos u)
    · refine Filter.Eventually.of_forall fun u => ?_
      have hcont : Continuous fun t : ℝ => f (Real.sqrt t • u) * (heatRho 1 u : ℂ) :=
        (hf.comp (Real.continuous_sqrt.smul continuous_const)).mul continuous_const
      have h0 := hcont.tendsto 0
      simp only [Real.sqrt_zero, zero_smul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
  -- the limit integral
  have hval : ∫ u : Space H T, f 0 * (heatRho 1 u : ℂ) = f 0 * ((Real.pi ^ H : ℝ) : ℂ) := by
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal, integral_heatRho one_pos]
  rw [hval] at hlim
  have hfin : Filter.Tendsto
      (fun t : ℝ => ((Real.pi ^ (-(H : ℝ)) : ℝ) : ℂ)
        * ∫ u : Space H T, f (Real.sqrt t • u) * (heatRho 1 u : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) := by
    have h := hlim.const_mul ((Real.pi ^ (-(H : ℝ)) : ℝ) : ℂ)
    have hπ : ((Real.pi ^ (-(H : ℝ)) : ℝ) : ℂ) * (f 0 * ((Real.pi ^ H : ℝ) : ℂ)) = f 0 := by
      rw [mul_comm (f 0), ← mul_assoc, ← Complex.ofReal_mul, Real.rpow_neg Real.pi_pos.le,
        Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ Real.pi_ne_zero)]
      simp
    rwa [hπ] at h
  refine hfin.congr' ?_
  refine eventually_nhdsWithin_of_forall fun t ht => ?_
  have ht' : 0 < t := ht
  have hden : (fun x : Space H T => f x * heatDensity t x)
      = fun x => f x * (heatRho t x : ℂ) :=
    funext fun x => by rw [heatDensity_eq_ofReal ht' x]
  simp only [heatIntegral]
  rw [hden, integral_mul_heatRho ht' f]

/-- Statement U0(b) of `SPEC.md`: `∫_X dvol K_t = 1` for every `t > 0`, and
`∫_X dvol K_t f → f 0` as `t → 0` for bounded continuous `f`. -/
theorem u0b (H T : ℕ) : U0b H T :=
  ⟨fun _ ht => heatIntegral_one ht, fun f hf hb => heatIntegral_tendsto f hf hb⟩

end HTProof
