module

public import HTProof.Analysis.Enveloped
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Absolutely summable mixtures of smooth test functions

Layer A, for U8. A family bounded at every derivative order
admits all ℓ¹ combinations with the same type of bounds.
-/

@[expose] public section
noncomputable section

namespace HTProof.SmoothFamily

open MeasureTheory Filter Topology
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Weights (I : Type) := lp (fun _ : I => ℂ) 1

theorem hasSum_norm (w : Weights I) : HasSum (fun i => ‖w i‖) ‖w‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) w

def Family (f : I → E → ℂ) : Prop :=
  (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C

variable {f : I → E → ℂ} (hf : Family f)

def combine (f : I → E → ℂ) (w : Weights I) (x : E) := ∑' i, w i * f i x

include hf

theorem bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖f i x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hf.2 0
  exact ⟨C,hC,fun i x => by simpa using h i x⟩

theorem summable (w : Weights I) (x : E) : Summable (fun i => w i * f i x) := by
  obtain ⟨C,_,h⟩ := bound hf
  refine Summable.of_norm_bounded ((hasSum_norm w).mul_right C).summable fun i => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h i x) (norm_nonneg _)

theorem combine_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ w x, ‖combine f w x‖ ≤ ‖w‖ * C := by
  obtain ⟨C,hC,h⟩ := bound hf
  refine ⟨C,hC,fun w x => tsum_of_norm_bounded ((hasSum_norm w).mul_right C) fun i => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h i x) (norm_nonneg _)

theorem combine_smooth (w : Weights I) : Enveloped (fun _ => 1) (combine f w) := by
  choose C hC h using hf.2
  let g := fun (i : I) (x : E) => w i * f i x
  have hg (i : I) : ContDiff ℝ (⊤ : ℕ∞) (g i) := contDiff_const.mul (hf.1 i)
  have hs (k : ℕ) : HasSum (fun i => ‖w i‖ * C k) (‖w‖ * C k) :=
    (hasSum_norm w).mul_right _
  have hb (k : ℕ) (i : I) (x : E) (_ : (k : ℕ∞) ≤ (⊤ : ℕ∞)) :
      ‖iteratedFDeriv ℝ k (g i) x‖ ≤ ‖w i‖ * C k := by
    have hfi : ContDiffAt ℝ k (f i) x := (hf.1 i).contDiffAt.of_le (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ k (fun z => w i • f i z) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' hfi,norm_smul]
    exact mul_le_mul_of_nonneg_left (h k i x) (norm_nonneg _)
  refine ⟨contDiff_tsum hg (fun k _ => (hs k).summable) hb,fun k => ⟨‖w‖ * C k,fun x => ?_⟩⟩
  change ‖iteratedFDeriv ℝ k (fun z => ∑' i, g i z) x‖ ≤ _
  rw [iteratedFDeriv_tsum hg (fun k _ => (hs k).summable) hb le_top,mul_one]
  exact tsum_of_norm_bounded (hs k) (fun i => hb k i x le_top)

omit hf [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem combine_single (i : I) : combine f (lp.single 1 i 1) = f i := by
  funext x
  rw [combine,tsum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

end HTProof.SmoothFamily
end
