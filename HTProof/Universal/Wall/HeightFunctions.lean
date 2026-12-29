module

public import HTProof.Universal.Wall.LetterWeights
public import HTProof.Universal.Wall.LocalLimit
public import HTProof.Analysis.GaussianBounds

/-!
# The functions of the height

Layer U, for statement D13 of `SPEC.md`. The function `½ erf(u/√L)` is smooth with bounded
derivatives (`bounded_halfErf`), and its derivative is the negative of `jumpSlope L`. The functions
`plateau L j m k` converge in the sense of `LocalLimit` to `m + ½ j erf(u/√L)`, where `u` is the
height (`plateau_limit`). Each of them is smooth with compact support (`plateau_smooth`,
`plateau_compact`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory Filter Topology
open scoped Classical

/-! ### One real variable -/

/-- A bounded function whose derivative has bounded derivatives. -/
theorem BoundedDerivs.of_hasDerivAt {f f' : ℝ → ℂ} {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (hd : ∀ x, HasDerivAt f (f' x) x) (h : BoundedDerivs f') : BoundedDerivs f := by
  have he : deriv f = f' := funext fun x => (hd x).deriv
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, he ▸ h.1⟩, fun k => ?_⟩
  cases k with
  | zero => exact ⟨C, by simpa using hb⟩
  | succ k =>
    obtain ⟨C, hC⟩ := h.2 k
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', he,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC x

variable {L : ℝ} (hL : 0 < L)
include hL

/-- The derivative of `jump L` has bounded derivatives. -/
theorem bounded_jumpSlope : BoundedDerivs fun u : ℝ => (jumpSlope L u : ℂ) := by
  have hp (u : ℝ) : 0 ≤ u^2 := sq_nonneg u
  have h1 : Slow (fun u : ℝ => u^2) fun u : ℝ => (u : ℂ) :=
    Slow.linear hp Complex.ofRealCLM one_pos fun u => by simp
  have h2 := (((h1.mul h1).const_mul (-(L : ℂ)⁻¹)).exp hp (inv_pos.mpr hL)).weaken
    (q := fun _ => 1) (fun _ => by positivity) fun u => by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_one_iff.mpr (le_of_eq ?_)
      norm_cast
      ring
  convert (h2.const_mul (-(√(Real.pi*L))⁻¹ : ℝ)).boundedDerivs using 2 with u
  simp only [jumpSlope, Function.comp_apply]
  push_cast
  congr 2
  ring

/-- The function `½ erf(u/√L)` has bounded derivatives. -/
theorem bounded_halfErf : BoundedDerivs fun u : ℝ => (halfErf L u : ℂ) := by
  refine BoundedDerivs.of_hasDerivAt (C := 1) (f' := fun u => -1 * (jumpSlope L u : ℂ))
    (fun u => ?_) (fun u => ?_) ((bounded_jumpSlope hL).const_mul _)
  · have h1 := abs_le.mp (abs_jump_le u hL)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    rw [jump] at h1
    rcases lt_trichotomy u 0 with h | h | h
    · simp only [sign_neg h, SignType.coe_neg_one] at h1
      constructor <;> linarith [h1.1, h1.2]
    · simp only [h, sign_zero, SignType.coe_zero] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
    · simp only [sign_pos h, SignType.coe_one] at h1
      constructor <;> linarith [h1.1, h1.2]
  · simpa using (hasDerivAt_halfErf hL u).ofReal_comp

omit hL

/-! ### Functions of the position -/

/-- The position of the vertex `v`, as a linear map. -/
abbrev positionOf {n H T : ℕ} (v : Fin n) : (Fin n → Space H T) →L[ℝ] Space H T :=
  ContinuousLinearMap.proj v

variable {h t : ℕ}

/-- The height as a linear map. -/
def heightMap : Space (h+0) (t+1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (Fin.last t)).comp (ContinuousLinearMap.snd ℝ _ _)

/-- A function of the height with bounded derivatives. -/
theorem bounded_height {f : ℝ → ℂ} (hf : BoundedDerivs f) :
    BoundedDerivs fun x : Space (h+0) (t+1) => f (height x) := hf.comp_linear heightMap

/-- The limit of the test functions `plateau L j m k`. -/
def plateauLimit (L : ℝ) (j m : ℂ) (x : Space (h+0) (t+1)) : ℂ := m + j * (halfErf L (height x) : ℂ)

theorem bounded_plateauLimit (hL : 0 < L) (j m : ℂ) :
    BoundedDerivs (plateauLimit (h := h) (t := t) L j m) :=
  (BoundedDerivs.const m).add ((bounded_height (bounded_halfErf hL)).const_mul j)

theorem cutoff_compact {H T : ℕ} : HasCompactSupport (cutoff (H := H) (T := T)) :=
  (ContDiffBump.hasCompactSupport _).comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero

/-- The dilated cut-off functions are eventually one near every point. -/
theorem cutoff_limit {H T : ℕ} :
    LocalLimit (fun k (x : Space H T) => cutoff (((k : ℝ)+1)⁻¹ • x)) fun _ => 1 := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (cutoff (H := H) (T := T)) :=
    Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)
  have hb : Enveloped (fun _ => 1) (cutoff (H := H) (T := T)) := by
    refine ⟨hs, fun k => ?_⟩
    obtain ⟨C, hC⟩ := (cutoff_compact.iteratedFDeriv k).exists_bound_of_continuous
      (hs.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    exact ⟨C, by simpa only [mul_one] using hC⟩
  have hf := SmoothFamily.dilate_family hb
  rw [show SmoothFamily.dilate cutoff =
      fun (k : ℕ) (x : Space H T) => cutoff (((k : ℝ)+1)⁻¹ • x) from
    funext fun k => funext fun x => by rw [SmoothFamily.dilate, one_div]] at hf
  refine ⟨⟨hf.1, by simpa only [mul_one] using hf.2⟩, fun x => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with k hk
  have hx : x ∈ Metric.ball (0 : Space H T) ((k : ℝ)+1) := by
    rw [mem_ball_zero_iff]
    have : (N : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  rw [mem_ball_zero_iff] at hy
  have hk0 : 0 < (k : ℝ)+1 := by positivity
  rw [cutoff, ContDiffBump.one_of_mem_closedBall, Complex.ofReal_one]
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hk0]
  simpa using hy.le

variable (hL : 0 < L) (m j : ℂ) (k : ℕ)

/-- **The test functions `plateau L j m k` converge** to `m + ½ j erf(u/√L)`. -/
theorem plateau_limit (hL : 0 < L) (j m : ℂ) :
    LocalLimit (plateau (h := h) (t := t) L j m) (plateauLimit L j m) :=
  (cutoff_limit.mul (.const (bounded_plateauLimit hL j m))).congr (fun _ _ => rfl)
    fun _ => (one_mul _).symm

include hL in
theorem plateau_smooth : ContDiff ℝ (⊤ : ℕ∞) (plateau (h := h) (t := t) L j m k) :=
  (plateau_limit hL j m).uniform.1 k

theorem plateau_compact : HasCompactSupport (plateau (h := h) (t := t) L j m k) :=
  (cutoff_compact.comp_homeomorph
    (Homeomorph.smulOfNeZero (((k : ℝ)+1)⁻¹) (by positivity))).mul_right

end HTProof
end
