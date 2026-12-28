module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.Basic

/-!
# Smooth functions with an envelope

Layer A of `SPEC.md`: no graph and no field appears here.

`Enveloped g f`: the function `f` is smooth and each of its derivatives, of every order, is
bounded by a constant times the function `g`. With `g = 1` these are the smooth functions with
bounded derivatives; with `g` the indicator of a region they are those supported in the region;
with `g` a Gaussian in some variables they decay in those variables.

The class is closed under sums, multiples and directional derivatives; a rescaling of the
variable rescales the envelope.
-/

@[expose] public section

namespace HTProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function `f` is smooth and all its derivatives are bounded by multiples of `g`. -/
def Enveloped (g : E → ℝ) (f : E → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C * g x

namespace Enveloped

variable {g : E → ℝ} {f h : E → ℂ}

theorem contDiffAt (hf : Enveloped g f) (k : ℕ) (x : E) : ContDiffAt ℝ k f x :=
  hf.1.contDiffAt.of_le (by exact_mod_cast le_top)

theorem differentiable (hf : Enveloped g f) : Differentiable ℝ f :=
  hf.1.differentiable (by simp)

/-- The function is bounded by a multiple of the envelope. -/
theorem exists_norm_le (hf : Enveloped g f) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * g x := by
  obtain ⟨C, hC⟩ := hf.2 0
  exact ⟨C, fun x => by simpa [norm_iteratedFDeriv_zero] using hC x⟩

/-- The derivative is bounded by a multiple of the envelope. -/
theorem exists_norm_fderiv_le (hf : Enveloped g f) : ∃ C : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ C * g x := by
  obtain ⟨C, hC⟩ := hf.2 1
  exact ⟨C, fun x => by simpa [norm_iteratedFDeriv_one] using hC x⟩

theorem add (hf : Enveloped g f) (hh : Enveloped g h) : Enveloped g (fun x => f x + h x) := by
  refine ⟨hf.1.add hh.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  obtain ⟨C', hC'⟩ := hh.2 k
  refine ⟨C + C', fun x => ?_⟩
  have e : iteratedFDeriv ℝ k (fun x => f x + h x) x
      = iteratedFDeriv ℝ k f x + iteratedFDeriv ℝ k h x :=
    iteratedFDeriv_add_apply (hf.contDiffAt k x) (hh.contDiffAt k x)
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC x) (hC' x))

theorem zero : Enveloped g (fun _ : E => (0 : ℂ)) :=
  ⟨contDiff_const, fun k => ⟨0, fun x => by
    have h : iteratedFDeriv ℝ k (fun y : E => (0 : ℂ) • (0 : ℂ)) x
        = (0 : ℂ) • iteratedFDeriv ℝ k (fun _ : E => (0 : ℂ)) x :=
      iteratedFDeriv_const_smul_apply' contDiff_const.contDiffAt
    simp only [zero_smul] at h
    rw [h, norm_zero, zero_mul]⟩⟩

theorem sum {κ : Type*} (s : Finset κ) (F : κ → E → ℂ) (h : ∀ i ∈ s, Enveloped g (F i)) :
    Enveloped g (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Enveloped g (fun _ : E => (0 : ℂ)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem const_mul (hf : Enveloped g f) (c : ℂ) : Enveloped g (fun x => c * f x) := by
  refine ⟨contDiff_const.mul hf.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  refine ⟨‖c‖ * C, fun x => ?_⟩
  have hfun : (fun x => c * f x) = fun x => c • f x :=
    funext fun x => (smul_eq_mul c (f x)).symm
  have e : iteratedFDeriv ℝ k (fun x => c • f x) x = c • iteratedFDeriv ℝ k f x :=
    iteratedFDeriv_const_smul_apply' (hf.contDiffAt k x)
  rw [hfun, e, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

/-- A rescaling of the variable: the rescaled function has the rescaled envelope. -/
theorem comp_smul (hf : Enveloped g f) (r : ℝ) :
    Enveloped (fun x => g (r • x)) (fun x => f (r • x)) := by
  refine ⟨hf.1.comp (contDiff_const_smul r), fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  refine ⟨|r| ^ k * C, fun x => ?_⟩
  have e := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := k) r
    (hf.1.of_le (by exact_mod_cast le_top))) x
  rw [e, norm_smul, norm_pow, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC (r • x)) (pow_nonneg (abs_nonneg r) k)

/-- A directional derivative of an enveloped function is enveloped. -/
theorem fderiv_apply (hf : Enveloped g f) (v : E) : Enveloped g (fun x => fderiv ℝ f x v) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.1.fderiv_right (by exact_mod_cast le_rfl)
  refine ⟨hd.clm_apply contDiff_const, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 (k + 1)
  refine ⟨‖v‖ * C, fun x => ?_⟩
  have e := norm_iteratedFDeriv_clm_apply_const (c := v) (n := k) (hd.contDiffAt (x := x))
    (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at e
  rw [mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))

end Enveloped

end HTProof
