module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Complex.Exponential

/-!
# Expansion of an exponential under the integral

Layer A of `SPEC.md`: no graph and no field appears here.

`hasSum_integral_exp_add`: if `|w| exp(|α| + |β|)` is integrable, then
`∫ w exp(α + β) = ∑_{j,k} ∫ w α^j/j! β^k/k!`, as a sum over pairs.
-/

@[expose] public section

namespace HTProof

open MeasureTheory

/-- The exponential of a sum of two complex numbers, as a sum over pairs. -/
theorem hasSum_exp_add (a b : ℂ) :
    HasSum (fun jk : ℕ × ℕ =>
      a ^ jk.1 / (jk.1.factorial : ℂ) * (b ^ jk.2 / (jk.2.factorial : ℂ)))
      (Complex.exp (a + b)) := by
  have ha : HasSum (fun j : ℕ => a ^ j / (j.factorial : ℂ)) (Complex.exp a) := by
    have h := NormedSpace.expSeries_div_hasSum_exp a
    rwa [← Complex.exp_eq_exp_ℂ] at h
  have hb : HasSum (fun k : ℕ => b ^ k / (k.factorial : ℂ)) (Complex.exp b) := by
    have h := NormedSpace.expSeries_div_hasSum_exp b
    rwa [← Complex.exp_eq_exp_ℂ] at h
  have hs := summable_mul_of_summable_norm (NormedSpace.norm_expSeries_div_summable a)
    (NormedSpace.norm_expSeries_div_summable b)
  have h := ha.mul hb hs
  rw [Complex.exp_add]
  exact h

/-- The exponential of a sum of two real numbers, as a sum over pairs. -/
theorem hasSum_real_exp_add (r s : ℝ) :
    HasSum (fun jk : ℕ × ℕ =>
      r ^ jk.1 / (jk.1.factorial : ℝ) * (s ^ jk.2 / (jk.2.factorial : ℝ)))
      (Real.exp (r + s)) := by
  have hr : HasSum (fun j : ℕ => r ^ j / (j.factorial : ℝ)) (Real.exp r) := by
    have h := NormedSpace.expSeries_div_hasSum_exp r
    rwa [← Real.exp_eq_exp_ℝ] at h
  have hs' : HasSum (fun k : ℕ => s ^ k / (k.factorial : ℝ)) (Real.exp s) := by
    have h := NormedSpace.expSeries_div_hasSum_exp s
    rwa [← Real.exp_eq_exp_ℝ] at h
  have hs := summable_mul_of_summable_norm (NormedSpace.norm_expSeries_div_summable r)
    (NormedSpace.norm_expSeries_div_summable s)
  have h := hr.mul hs' hs
  rw [Real.exp_add]
  exact h

/-- **The exponential series under the integral.** If `|w| exp(|α| + |β|)` is integrable, the
integral of `w exp(α + β)` is the sum over pairs `(j, k)` of the integrals of
`w α^j/j! β^k/k!`. -/
theorem hasSum_integral_exp_add {X : Type*} [MeasurableSpace X] (μ : Measure X) {w α β : X → ℂ}
    (hw : AEStronglyMeasurable w μ) (hα : AEStronglyMeasurable α μ)
    (hβ : AEStronglyMeasurable β μ)
    (hint : Integrable (fun x => ‖w x‖ * Real.exp (‖α x‖ + ‖β x‖)) μ) :
    HasSum (fun jk : ℕ × ℕ => ∫ x, w x * (α x ^ jk.1 / (jk.1.factorial : ℂ)
        * (β x ^ jk.2 / (jk.2.factorial : ℂ))) ∂μ)
      (∫ x, w x * Complex.exp (α x + β x) ∂μ) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ → X → ℂ, F = fun jk x =>
      w x * (α x ^ jk.1 / (jk.1.factorial : ℂ) * (β x ^ jk.2 / (jk.2.factorial : ℂ))) :=
    ⟨_, rfl⟩
  have hnorm : ∀ jk x, ‖F jk x‖ = ‖w x‖ * (‖α x‖ ^ jk.1 / (jk.1.factorial : ℝ)
      * (‖β x‖ ^ jk.2 / (jk.2.factorial : ℝ))) := by
    intro jk x
    simp only [hF, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  have hsumx : ∀ x, HasSum (fun jk => ‖F jk x‖) (‖w x‖ * Real.exp (‖α x‖ + ‖β x‖)) :=
    fun x => by
      have h := (hasSum_real_exp_add ‖α x‖ ‖β x‖).mul_left ‖w x‖
      simp only [hnorm]
      exact h
  have hle : ∀ jk x, ‖F jk x‖ ≤ ‖w x‖ * Real.exp (‖α x‖ + ‖β x‖) := fun jk x =>
    le_hasSum (hsumx x) jk fun _ _ => norm_nonneg _
  have hFmeas : ∀ jk, AEStronglyMeasurable (F jk) μ := fun jk => by
    have hc : Continuous fun ab : ℂ × ℂ =>
        ab.1 ^ jk.1 / (jk.1.factorial : ℂ) * (ab.2 ^ jk.2 / (jk.2.factorial : ℂ)) := by
      fun_prop
    have h := hw.mul (hc.comp_aestronglyMeasurable (hα.prodMk hβ))
    rw [hF]
    exact h
  have hFint : ∀ jk, Integrable (F jk) μ := fun jk =>
    hint.mono' (hFmeas jk) (Filter.Eventually.of_forall fun x => hle jk x)
  have hsum : Summable fun jk => ∫ x, ‖F jk x‖ ∂μ := by
    refine summable_of_sum_le (c := ∫ x, ‖w x‖ * Real.exp (‖α x‖ + ‖β x‖) ∂μ)
      (fun jk => integral_nonneg fun x => norm_nonneg _) fun u => ?_
    rw [← integral_finsetSum u fun jk _ => (hFint jk).norm]
    exact integral_mono (integrable_finsetSum u fun jk _ => (hFint jk).norm) hint fun x =>
      sum_le_hasSum u (fun _ _ => norm_nonneg _) (hsumx x)
  have hmain := hasSum_integral_of_summable_integral_norm hFint hsum
  have htsum : ∀ x, ∑' jk, F jk x = w x * Complex.exp (α x + β x) := fun x => by
    have h := ((hasSum_exp_add (α x) (β x)).mul_left (w x)).tsum_eq
    rw [hF]
    exact h
  simp only [htsum] at hmain
  rw [hF] at hmain
  exact hmain

end HTProof
