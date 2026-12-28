module

public import HTProof.Analysis.Enveloped
public import HTProof.Analysis.FibreIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Uniform bounds on test functions

Layer A, for U8. The index can vary with another integration
variable. A bound for each function separately would not suffice.
-/

@[expose] public section
noncomputable section
namespace HTProof

variable {E X ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {g : E → ℝ}

/-- The constants in the derivative bounds are independent of the index. -/
def UniformTests (g : E → ℝ) (f : ι → E → ℂ) : Prop :=
  (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C * g x

namespace UniformTests
variable {f u : ι → E → ℂ}

theorem of_one {a : E → ℂ} (hg : ∀ x, 0 ≤ g x) (ha : Enveloped g a) :
    UniformTests g (fun _ : Unit => a) := by
  refine ⟨fun _ => ha.1,fun k => ?_⟩
  obtain ⟨C,h⟩ := ha.2 k
  exact ⟨|C|,abs_nonneg _,fun _ x => (h x).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (hg x))⟩

theorem each (hf : UniformTests g f) (i : ι) : Enveloped g (f i) := by
  refine ⟨hf.1 i,fun k => ?_⟩
  obtain ⟨C,_,h⟩ := hf.2 k
  exact ⟨C,h i⟩

theorem norm (hf : UniformTests g f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖f i x‖ ≤ C * g x := by
  obtain ⟨C,hc,h⟩ := hf.2 0
  exact ⟨C,hc,fun i x => by simpa using h i x⟩

theorem const_mul (hf : UniformTests g f) (c : ℂ) :
    UniformTests g (fun i x => c * f i x) := by
  refine ⟨fun i => ((hf.each i).const_mul c).1,fun k => ?_⟩
  obtain ⟨C,hc,h⟩ := hf.2 k
  refine ⟨‖c‖*C,mul_nonneg (norm_nonneg _) hc,fun i x => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun y => c • f i y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((hf.each i).contDiffAt k x),norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i x) (norm_nonneg _)

theorem add (hf : UniformTests g f) (hu : UniformTests g u) :
    UniformTests g (fun i x => f i x + u i x) := by
  refine ⟨fun i => (hf.1 i).add (hu.1 i),fun k => ?_⟩
  obtain ⟨C,hc,h⟩ := hf.2 k
  obtain ⟨B,hb,b⟩ := hu.2 k
  refine ⟨C+B,add_nonneg hc hb,fun i x => ?_⟩
  change ‖iteratedFDeriv ℝ k (f i + u i) x‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hf.each i).contDiffAt k x) ((hu.each i).contDiffAt k x),
    add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h i x) (b i x))

theorem rescale (hf : UniformTests g f) (r : ℝ) :
    UniformTests (fun x => g (r • x)) (fun i x => f i (r • x)) := by
  refine ⟨fun i => ((hf.each i).comp_smul r).1,fun k => ?_⟩
  obtain ⟨C,hc,h⟩ := hf.2 k
  refine ⟨|r|^k*C,by positivity,fun i x => ?_⟩
  rw [congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := k) r
    ((hf.1 i).of_le (by exact_mod_cast le_top))) x,norm_smul,norm_pow,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i _) (by positivity)

theorem directions (hf : UniformTests g f) {v : κ → E} {B : ℝ} (hb : 0 ≤ B)
    (hv : ∀ j, ‖v j‖ ≤ B) :
    UniformTests g (fun p : ι × κ => fun x => fderiv ℝ (f p.1) x (v p.2)) := by
  refine ⟨fun p => ((hf.each p.1).fderiv_apply _).1,fun k => ?_⟩
  obtain ⟨C,hc,h⟩ := hf.2 (k+1)
  refine ⟨B*C,mul_nonneg hb hc,fun p x => ?_⟩
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (f p.1)) :=
    (hf.1 p.1).fderiv_right (by exact_mod_cast le_rfl)
  have e := norm_iteratedFDeriv_clm_apply_const (c := v p.2) (n := k)
    (hd.contDiffAt (x := x)) (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at e
  rw [mul_assoc]
  exact e.trans (mul_le_mul (hv p.2) (h p.1 x) (norm_nonneg _) hb)

theorem deriv (hf : UniformTests g f) (v : E) :
    UniformTests g (fun i x => fderiv ℝ (f i) x v) := by
  have hu := hf.directions (v := fun _ : Unit => v) (norm_nonneg v) (fun _ => le_rfl)
  refine ⟨fun i => hu.1 (i,()),fun k => ?_⟩
  obtain ⟨C,hc,h⟩ := hu.2 k
  exact ⟨C,hc,fun i => h (i,())⟩

/-- Divide out the first envelope before taking the second-variable slices. -/
theorem slices {F : ι → E × X → ℂ} (hg : ∀ x, 0 < g x)
    (hf : UniformTests (fun p => g p.1) F) :
    UniformTests 1 (fun i : ι × E => fun y => (g i.2 : ℂ)⁻¹ * F i.1 (i.2,y)) := by
  refine ⟨fun i => contDiff_const.mul ((hf.1 _).comp (contDiff_const.prodMk contDiff_id)),
    fun k => ?_⟩
  obtain ⟨C,hc,h⟩ := hf.2 k
  let L := ContinuousLinearMap.inr ℝ E X
  refine ⟨C * ∏ _ : Fin k, ‖L‖,by positivity,fun ⟨i,x⟩ y => ?_⟩
  let u := fun p : E × X => F i ((x,0) + p)
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := (hf.1 i).comp (contDiff_const.add contDiff_id)
  have e : (fun y : X => F i (x,y)) = u ∘ L := by funext z; simp [u,L]
  change ‖iteratedFDeriv ℝ k (fun z => (g x : ℂ)⁻¹ • (fun y : X => F i (x,y)) z) y‖ ≤ _ * 1
  rw [e,iteratedFDeriv_const_smul_apply' ((hu.comp L.contDiff).contDiffAt.of_le
    (by exact_mod_cast le_top)),norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (hg x),L.iteratedFDeriv_comp_right hu y (by exact_mod_cast le_top),mul_one,
    inv_mul_le_iff₀ (hg x)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have he : ‖iteratedFDeriv ℝ k u (L y)‖ ≤ C * g x := by
    unfold u
    rw [iteratedFDeriv_comp_add_left]
    simpa [L] using h i (x,y)
  rw [← mul_assoc,mul_comm (g x)]
  exact mul_le_mul_of_nonneg_right he (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end UniformTests
end HTProof
end
