module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Products of powers of several variables

Layer A: no graph and no field appears here.

* `le_prod_rpow_of_forall_le_sqrt`: if `A ∏ t ≤ C √t_e` for every one of the `N` positive variables
  `t_e`, then `A ≤ C ∏ t_e ^ (-1 + 1 / (2 N))`.
* `rpow_integrable`: a product of powers with an exponent above `-1` is integrable on the cube
  `(0, L]^ι`. `integral_prod_rpow_Ioc` is the value of the integral.
-/

@[expose] public section

namespace HTProof

open MeasureTheory

variable {m : ℕ}

/-- If `A ∏ t ≤ C √t_e` for each of the `m + 1` variables, then
`A ≤ C ∏ t_e ^ (-1 + 1 / (2 (m + 1)))`. -/
theorem le_prod_rpow_of_forall_le_sqrt {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (t : Fin (m + 1) → ℝ) (ht : ∀ e, 0 < t e)
    (h : ∀ e, A * ∏ e', t e' ≤ C * Real.sqrt (t e)) :
    A ≤ C * ∏ e, t e ^ (-1 + 1 / (2 * ((m : ℝ) + 1))) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ e, t e := ⟨_, rfl⟩
  have hPpos : 0 < P := by
    rw [hP]
    exact Finset.prod_pos fun e _ => ht e
  have hQ0 : 0 ≤ A * P := mul_nonneg hA hPpos.le
  have hpow : (A * P) ^ (m + 1) ≤ C ^ (m + 1) * ∏ e, Real.sqrt (t e) := by
    calc (A * P) ^ (m + 1) = ∏ _e : Fin (m + 1), (A * P) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ e : Fin (m + 1), (C * Real.sqrt (t e)) :=
          Finset.prod_le_prod₀ (fun _ _ => hQ0) fun e _ => by
            have he := h e
            rw [← hP] at he
            exact he
      _ = C ^ (m + 1) * ∏ e, Real.sqrt (t e) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∏ e, t e ^ (1 / (2 * ((m : ℝ) + 1))) := ⟨_, rfl⟩
  have hroot : A * P ≤ C * X := by
    have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
    have h1 := Real.rpow_le_rpow (pow_nonneg hQ0 _) hpow hm1
    rw [Real.pow_rpow_inv_natCast hQ0 (Nat.succ_ne_zero m),
      Real.mul_rpow (pow_nonneg hC _) (Finset.prod_nonneg fun e _ => Real.sqrt_nonneg _),
      Real.pow_rpow_inv_natCast hC (Nat.succ_ne_zero m),
      ← Real.finsetProd_rpow _ _ (fun e _ => Real.sqrt_nonneg _)] at h1
    have h2 : ∀ e, Real.sqrt (t e) ^ ((m + 1 : ℕ) : ℝ)⁻¹
        = t e ^ (1 / (2 * ((m : ℝ) + 1))) := fun e => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (ht e).le]
      congr 1
      push_cast
      field_simp
    simp only [h2] at h1
    rw [hX]
    exact h1
  have hY : ∏ e, t e ^ (-1 + 1 / (2 * ((m : ℝ) + 1))) = P⁻¹ * X := by
    have h3 : ∀ e, t e ^ (-1 + 1 / (2 * ((m : ℝ) + 1)))
        = (t e)⁻¹ * t e ^ (1 / (2 * ((m : ℝ) + 1))) := fun e => by
      rw [Real.rpow_add (ht e), Real.rpow_neg_one]
    simp only [h3]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← hP, ← hX]
  rw [hY]
  calc A = (A * P) / P := by field_simp
    _ ≤ (C * X) / P := div_le_div_of_nonneg_right hroot hPpos.le
    _ = C * (P⁻¹ * X) := by field_simp

/-- A product of powers with exponent above `-1` is integrable on the cube `(0, L]^ι`. -/
theorem rpow_integrable (ι : Type*) [Fintype ι] {ρ : ℝ} (hρ : -1 < ρ) {L : ℝ}
    (hL : 0 ≤ L) :
    IntegrableOn (fun t : ι → ℝ => ∏ j, t j ^ ρ) (Set.pi Set.univ fun _ => Set.Ioc (0 : ℝ) L) := by
  have h1 : Integrable (fun x : ℝ => x ^ ρ) ((volume : Measure ℝ).restrict (Set.Ioc 0 L)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp
      (intervalIntegral.intervalIntegrable_rpow' hρ)
  have h := Integrable.fintype_prod (ι := ι) (f := fun _ (x : ℝ) => x ^ ρ)
    (μ := fun _ => (volume : Measure ℝ).restrict (Set.Ioc 0 L)) fun _ => h1
  rw [← Measure.restrict_pi_pi] at h
  rw [IntegrableOn, volume_pi]
  exact h

/-- A product of powers with exponent above `-1` is integrable on the cube `(0, L]^N`. -/
theorem integrableOn_prod_rpow_Ioc (N : ℕ) {ρ : ℝ} (hρ : -1 < ρ) {L : ℝ} (hL : 0 ≤ L) :
    IntegrableOn (fun t : Fin N → ℝ => ∏ j, t j ^ ρ)
      (Set.pi Set.univ fun _ : Fin N => Set.Ioc (0 : ℝ) L) volume :=
  rpow_integrable (Fin N) hρ hL

/-- The integral of a product of powers over the cube `(0, L]^N`. -/
theorem integral_prod_rpow_Ioc (N : ℕ) {ρ : ℝ} (hρ : -1 < ρ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ t in Set.pi Set.univ fun _ : Fin N => Set.Ioc (0 : ℝ) L, ∏ e, t e ^ ρ
      = (L ^ (ρ + 1) / (ρ + 1)) ^ N := by
  have h1 : ∫ x in Set.Ioc (0 : ℝ) L, x ^ ρ = L ^ (ρ + 1) / (ρ + 1) := by
    rw [← intervalIntegral.integral_of_le hL, integral_rpow (Or.inl hρ),
      Real.zero_rpow (by linarith : ρ + 1 ≠ 0), sub_zero]
  have h2 := MeasureTheory.integral_fintype_prod_eq_prod (ι := Fin N) (𝕜 := ℝ)
    (μ := fun _ => (volume : Measure ℝ).restrict (Set.Ioc 0 L)) (fun _ (x : ℝ) => x ^ ρ)
  rw [← Measure.restrict_pi_pi] at h2
  rw [volume_pi, h2]
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end HTProof
