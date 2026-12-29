module

public import HTProof.Analysis.Enveloped
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Absolutely convergent combinations of smooth functions

Layer A, for statement U8 of `SPEC.md`, section 3. Let `f_i` be smooth functions whose derivatives
of every order are bounded uniformly in the index `i` (`Family`). For weights `w` in `ℓ¹` the
combination `∑_i w_i f_i` (`combine`) converges absolutely, it is bounded by a constant times the
norm of `w` (`combine_bound`), and it is smooth with bounded derivatives (`combine_smooth`).
-/

@[expose] public section
noncomputable section

namespace HTProof.SmoothFamily

open MeasureTheory Filter Topology
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The space `ℓ¹(I)` of the absolutely summable weights on the index set. -/
abbrev Weights (I : Type) := lp (fun _ : I => ℂ) 1

/-- The norm of `w` in `ℓ¹` is the sum of the absolute values. -/
theorem hasSum_norm (w : Weights I) : HasSum (fun i => ‖w i‖) ‖w‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) w

/-- **The smooth functions `f_i` have uniformly bounded derivatives**: for every order there is one
bound for all indices and all points. -/
def Family (f : I → E → ℂ) : Prop :=
  (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C

variable {f : I → E → ℂ} (hf : Family f)

/-- The combination `∑_i w_i f_i` of the functions with the weights `w`. -/
def combine (f : I → E → ℂ) (w : Weights I) (x : E) := ∑' i, w i * f i x

include hf

/-- The functions of a family with uniformly bounded derivatives are bounded by one constant. -/
theorem bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖f i x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hf.2 0
  exact ⟨C,hC,fun i x => by simpa using h i x⟩

/-- The combination converges absolutely at every point. -/
theorem summable (w : Weights I) (x : E) : Summable (fun i => w i * f i x) := by
  obtain ⟨C,_,h⟩ := bound hf
  refine Summable.of_norm_bounded ((hasSum_norm w).mul_right C).summable fun i => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h i x) (norm_nonneg _)

/-- The combination is bounded by a constant times the norm of the weights in `ℓ¹`. -/
theorem combine_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ w x, ‖combine f w x‖ ≤ ‖w‖ * C := by
  obtain ⟨C,hC,h⟩ := bound hf
  refine ⟨C,hC,fun w x => tsum_of_norm_bounded ((hasSum_norm w).mul_right C) fun i => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h i x) (norm_nonneg _)

/-- **The combination is smooth, and all its derivatives are bounded.** -/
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
/-- For the weight one at the index `i` and zero at all others the combination is `f_i`. -/
theorem combine_single (i : I) : combine f (lp.single 1 i 1) = f i := by
  funext x
  rw [combine,tsum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

end HTProof.SmoothFamily
end
