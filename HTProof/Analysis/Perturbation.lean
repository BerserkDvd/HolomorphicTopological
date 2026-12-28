module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A linear system with a small perturbation

Layer A of `SPEC.md`: no graph and no field appears here.

`tendsto_of_perturbed_linear`: let `M₀` be an injective linear map on a finite-dimensional
space, and let `X ε` solve `M₀ X + ε² M₁ X = M₀ X0` for every `ε > 0`. Then `X ε → X0` as
`ε → 0`.
-/

@[expose] public section

namespace HTProof

open Filter Topology

theorem tendsto_of_perturbed_linear {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (M₀ M₁ : V →ₗ[ℂ] W) (hM₀ : Function.Injective M₀) (X0 : V) (X : ℝ → V)
    (h : ∀ ε : ℝ, 0 < ε → M₀ (X ε) + ((ε ^ 2 : ℝ) : ℂ) • M₁ (X ε) = M₀ X0) :
    Tendsto X (𝓝[>] 0) (𝓝 X0) := by
  obtain ⟨R, hR⟩ := M₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hM₀)
  have hRM : ∀ x, R (M₀ x) = x := fun x => LinearMap.congr_fun hR x
  obtain ⟨L, hL⟩ : ∃ L : V →L[ℂ] V, ∀ x, L x = R (M₁ x) :=
    ⟨LinearMap.toContinuousLinearMap (R ∘ₗ M₁), fun x => rfl⟩
  have heq : ∀ ε : ℝ, 0 < ε → X ε - X0 = -(((ε ^ 2 : ℝ) : ℂ) • L (X ε)) := by
    intro ε hε
    have h1 := congrArg R (h ε hε)
    rw [map_add, map_smul, hRM, hRM, ← hL] at h1
    rw [← h1]
    abel
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ‖L‖ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact norm_nonneg _
  have hdiff : ∀ ε : ℝ, 0 < ε → ‖X ε - X0‖ ≤ ε ^ 2 * c * ‖X ε‖ := by
    intro ε hε
    rw [heq ε hε, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc ▸ L.le_opNorm (X ε)) (sq_nonneg ε)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (1 / (2 * (c + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min one_pos (by positivity)
  have hbound : ∀ ε ∈ Set.Ioo (0 : ℝ) δ, ‖X ε - X0‖ ≤ 2 * c * ‖X0‖ * ε ^ 2 := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε ≤ 1 := (hε.2.trans_le (hδ ▸ min_le_left _ _)).le
    have hε2 : ε ≤ 1 / (2 * (c + 1)) := (hε.2.trans_le (hδ ▸ min_le_right _ _)).le
    have hsmall : ε ^ 2 * c ≤ 1 / 2 := by
      have h1 : ε ^ 2 ≤ ε := by nlinarith
      have h2 : ε * c ≤ 1 / 2 := by
        have h3 : ε * (2 * (c + 1)) ≤ 1 := by
          have h4 := mul_le_mul_of_nonneg_right hε2 (by positivity : (0 : ℝ) ≤ 2 * (c + 1))
          rwa [one_div, inv_mul_cancel₀ (by positivity)] at h4
        nlinarith
      exact (mul_le_mul_of_nonneg_right h1 hc0).trans h2
    have hd := hdiff ε hε0
    have hX : ‖X ε‖ ≤ 2 * ‖X0‖ := by
      have h1 : ‖X ε‖ ≤ ‖X0‖ + ‖X ε - X0‖ := by
        have h2 := norm_add_le X0 (X ε - X0)
        rwa [add_sub_cancel] at h2
      have h3 : ε ^ 2 * c * ‖X ε‖ ≤ 1 / 2 * ‖X ε‖ :=
        mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
      linarith
    calc ‖X ε - X0‖ ≤ ε ^ 2 * c * ‖X ε‖ := hd
      _ ≤ ε ^ 2 * c * (2 * ‖X0‖) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg (sq_nonneg ε) hc0)
      _ = 2 * c * ‖X0‖ * ε ^ 2 := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun ε : ℝ => 2 * c * ‖X0‖ * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun ε : ℝ => 2 * c * ‖X0‖ * ε ^ 2 := by fun_prop
    have h0 := hcont.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [Ioo_mem_nhdsGT hδ0] with ε hε
  exact hbound ε hε

end HTProof
