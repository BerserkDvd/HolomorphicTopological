module

public import HTProof.Analysis.UniformTests

/-!
# Families of kernels which are bounded on smooth functions

Layer A, for statement U8 of `SPEC.md` with a defect (section 7). Let `K_j` be integrable functions
on `X`. The family is a `UniformKernel` if the integrals `∫ f_i K_j` are bounded for every family
`f_i` of smooth functions with uniformly bounded derivatives. The integrals of the absolute values
`|K_j|` need not be bounded.

Such kernels are applied to one variable of a function `F(x, y)`:
`applyTo μ w F x = ∫ F(x, y) w(y)`. Let `g` be a function with values in `(0, 1]`, and let `F` be
smooth with all derivatives bounded by multiples of `g(x)`. For an integrable function `w` the
result is smooth in `x` (`UniformKernel.smooth`), and it can be differentiated under the integral
(`UniformKernel.derivative`). If the derivatives of the functions `a_i(x, y)` are bounded by
multiples of `g(x)`, uniformly in `i`, the same is true for the functions `∫ a_i(x, y) K_j(y)`,
uniformly in `i` and `j` (`UniformKernel.integrate`).
-/

@[expose] public section
noncomputable section
namespace HTProof
open MeasureTheory Filter Topology

variable {E X ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ E] {μ : Measure X}
  {K : κ → X → ℂ} {g : E → ℝ}

/-- **A family of integrable kernels which is bounded on smooth functions**: for every family of
smooth functions `f i` with uniformly bounded derivatives the integrals `∫ f_i K_j` have one
bound. -/
def UniformKernel (μ : Measure X) (K : κ → X → ℂ) : Prop :=
  (∀ j, Integrable (K j) μ) ∧
  ∀ {α : Type} (f : α → X → ℂ), UniformTests 1 f →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, ‖∫ y, f i y * K j y ∂μ‖ ≤ C

namespace UniformKernel

/-- The integral `∫ F(x, y) w(y) dμ(y)` as a function of `x`. -/
def applyTo (μ : Measure X) (w : X → ℂ) (F : E × X → ℂ) (x : E) : ℂ :=
  ∫ y, F (x,y) * w y ∂μ

variable {w : X → ℂ} {F : E × X → ℂ}

/-- The integral `∫ F(x, y) w(y) dμ(y)` can be differentiated in `x` under the integral, if `w` is
integrable, all derivatives of `F` are bounded by multiples of `g(x)`, and `g` has values in
`(0, 1]`. -/
theorem derivative (hw : Integrable w μ) (hg : ∀ x, g x ∈ Set.Ioc (0 : ℝ) 1)
    (hf : Enveloped (fun p => g p.1) F) (x : E) :
    DifferentiableAt ℝ (applyTo μ w F) x ∧
    ∀ v : E, fderiv ℝ (applyTo μ w F) x v =
      applyTo μ w (fun p => fderiv ℝ F p (v,0)) x := by
  let D := fun (z : E) y => w y • (fderiv ℝ F (z,y)).comp (ContinuousLinearMap.inl ℝ E X)
  obtain ⟨C,hc⟩ := hf.exists_norm_le
  obtain ⟨B,hb⟩ := hf.exists_norm_fderiv_le
  have hle (A : ℝ) (x : E) : A * g x ≤ |A| := by
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hg x).1.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (hg x).2)
  have hI : Integrable (fun y => F (x,y) * w y) μ := by
    refine (hw.norm.const_mul |C|).mono'
      ((hf.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
        hw.aestronglyMeasurable) (.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hc (x,y)).trans (hle C x)) (norm_nonneg _)
  have hd (z : E) (y : X) : ‖D z y‖ ≤ ‖w y‖ * |B| := by
    unfold D
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine le_trans ?_ ((hb (z,y)).trans (hle B z))
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    simpa using (fderiv ℝ F (z,y)).le_opNorm ((ContinuousLinearMap.inl ℝ E X) v)
  have hD : Integrable (D x) μ := by
    have hcont : Continuous fun y => (fderiv ℝ F (x,y)).comp (ContinuousLinearMap.inl ℝ E X) :=
      ((hf.1.continuous_fderiv (by simp)).comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const
    exact (hw.norm.mul_const |B|).mono'
      (hw.aestronglyMeasurable.smul hcont.aestronglyMeasurable) (.of_forall (hd x))
  have h : HasFDerivAt (applyTo μ w F) (∫ y, D x y ∂μ) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z y => F (z,y) * w y)
      (F' := D) (bound := fun y => ‖w y‖ * |B|) univ_mem ?_ hI hD.aestronglyMeasurable
      (.of_forall fun y z _ => hd z y) (hw.norm.mul_const _) ?_
    · exact .of_forall fun z =>
        (hf.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
          hw.aestronglyMeasurable
    · exact .of_forall fun y z _ => ((hf.differentiable (z,y)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_left z y)).mul_const (w y)
  refine ⟨h.differentiableAt,fun v => ?_⟩
  rw [h.fderiv,ContinuousLinearMap.integral_apply hD]
  exact integral_congr_ae (.of_forall fun y => mul_comm (w y) _)

/-- The integral `∫ F(x, y) w(y) dμ(y)` is a smooth function of `x`, if `w` is integrable, all
derivatives of `F` are bounded by multiples of `g(x)`, and `g` has values in `(0, 1]`. -/
theorem smooth (hw : Integrable w μ) (hg : ∀ x, g x ∈ Set.Ioc (0 : ℝ) 1)
    (hf : Enveloped (fun p => g p.1) F) :
    ContDiff ℝ (⊤ : ℕ∞) (applyTo μ w F) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing F with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (derivative hw hg hf x).1.continuousAt)
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (derivative hw hg hf x).1,by simp,fun v => ?_⟩
    simp_rw [fun x => (derivative hw hg hf x).2 v]
    exact ih (hf.fderiv_apply (v,0))

omit [BorelSpace X] [FiniteDimensional ℝ E] in
/-- The integrals `∫ a_i(x, y) K_j(y) dμ(y)` are bounded by a multiple of `g(x)`, uniformly in `i`
and `j`, if the functions `a_i(x, y)` and their derivatives have such a bound, uniformly in `i`. -/
theorem value (hK : UniformKernel μ K) (hg : ∀ x, 0 < g x)
    {a : ι → E × X → ℂ} (ha : UniformTests (fun p => g p.1) a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j x, ‖applyTo μ (K j) (a i) x‖ ≤ C * g x := by
  obtain ⟨C,hc,h⟩ := hK.2 _ (UniformTests.slices hg ha)
  refine ⟨C,hc,fun i j x => ?_⟩
  have he := h (i,x) j
  simp only [mul_assoc,integral_const_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (hg x),inv_mul_le_iff₀ (hg x)] at he
  rw [mul_comm C]
  exact he

/-- **Uniform bounds are preserved by the integration with a bounded family of kernels.** If the
derivatives of the functions `a_i(x, y)` are bounded by multiples of `g(x)`, uniformly in `i`, the
same is true for the functions `∫ a_i(x, y) K_j(y) dμ(y)`, uniformly in `i` and `j`. No uniform
bound for the integrals of `|K_j|` is assumed. -/
theorem integrate (hK : UniformKernel μ K) (hg : ∀ x, g x ∈ Set.Ioc (0 : ℝ) 1)
    {a : ι → E × X → ℂ} (ha : UniformTests (fun p => g p.1) a) :
    UniformTests g (fun z : ι × κ => applyTo μ (K z.2) (a z.1)) := by
  refine ⟨fun z => smooth (hK.1 z.2) hg (ha.each z.1),fun k => ?_⟩
  induction k generalizing ι with
  | zero =>
    obtain ⟨C,hc,h⟩ := value hK (fun x => (hg x).1) ha
    exact ⟨C,hc,fun z x => by simpa using h z.1 z.2 x⟩
  | succ k ih =>
    let V := {v : E // ‖v‖ = 1}
    have hb := ha.directions (v := fun v : V => (v.val,(0 : X))) zero_le_one
      (fun v => by simp [v.prop])
    obtain ⟨C,hc,h⟩ := ih hb
    refine ⟨C,hc,fun ⟨i,j⟩ x => ?_⟩
    let f := applyTo μ (K j) (a i)
    change ‖iteratedFDeriv ℝ (k+1) f x‖ ≤ _
    rw [← norm_iteratedFDeriv_fderiv]
    have hn := mul_nonneg hc (hg x).1.le
    refine ContinuousMultilinearMap.opNorm_le_bound hn fun u => ?_
    refine ContinuousLinearMap.opNorm_le_of_unit_norm
      (mul_nonneg hn (Finset.prod_nonneg fun _ _ => norm_nonneg _)) fun v hv => ?_
    let L := ContinuousLinearMap.apply ℝ ℂ v
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) :=
      (smooth (hK.1 j) hg (ha.each i)).fderiv_right (by exact_mod_cast le_rfl)
    have he : L ∘ fderiv ℝ f = applyTo μ (K j) (fun p => fderiv ℝ (a i) p (v,0)) :=
      funext fun y => (derivative (hK.1 j) hg (ha.each i) y).2 v
    have he' : ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ f) x‖ ≤ C * g x := by
      rw [he]
      exact h ((i,⟨v,hv⟩),j) x
    have out := ((iteratedFDeriv ℝ k (L ∘ fderiv ℝ f) x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right he' (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    rw [L.iteratedFDeriv_comp_left hd.contDiffAt (by exact_mod_cast le_top)] at out
    exact out

end UniformKernel
end HTProof
end
