module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Rescaling a half-open cube

Layer A of `SPEC.md`. The dimension may be zero.
-/

@[expose] public section

namespace HTProof

open MeasureTheory
open scoped Pointwise

/-- Pull the integral over a positive cube back to the unit cube. -/
theorem setIntegral_cube_scale {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin m → ℝ) → E) {L : ℝ} (hL : 0 < L) :
    (∫ t in Set.pi Set.univ (fun _ : Fin m => Set.Ioc (0 : ℝ) L), f t) =
      ∫ u in Set.pi Set.univ (fun _ : Fin m => Set.Ioc (0 : ℝ) 1), L ^ m • f (L • u) := by
  have hset : L • (Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) 1) =
      Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) L := by
    ext t
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨u, hu, rfl⟩ i hi
      exact ⟨mul_pos hL (hu i hi).1, mul_le_of_le_one_right hL.le (hu i hi).2⟩
    · intro ht
      refine ⟨L⁻¹ • t, fun i hi => ⟨mul_pos (inv_pos.mpr hL) (ht i hi).1, ?_⟩,
        smul_inv_smul₀ hL.ne' _⟩
      simpa only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hL.ne'] using
        mul_le_mul_of_nonneg_left (ht i hi).2 (inv_pos.mpr hL).le
  rw [integral_smul, Measure.setIntegral_comp_smul_of_pos volume f _ hL, hset,
    Module.finrank_pi, Fintype.card_fin, smul_inv_smul₀ (pow_ne_zero m hL.ne')]

end HTProof
