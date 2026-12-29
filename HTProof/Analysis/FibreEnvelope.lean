module

public import HTProof.Analysis.UniformTests
public import HTProof.Analysis.Growth

/-!
# Marginals with a moving envelope

Layer A, for U8(d). A local integrable bound permits differentiation
under the integral. A uniform mass bound controls every resulting
derivative even if the centre of the envelope moves to infinity.

The bounds hold with the same constants for all smaller measures (`FibreEnvelope.integrate`), for
example for the restrictions of `μ` to arbitrary measurable sets (`FibreEnvelope.restrict`).
-/

@[expose] public section
noncomputable section
namespace HTProof
open MeasureTheory Filter Topology
variable {E X ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ E] {μ : Measure X} {g : E × X → ℝ}

/-- **An envelope which is integrable along the fibres**: near every `x` the functions `g (x, y)` of
`y` have a common integrable bound, and their integrals have bounds which do not depend on `x`. -/
structure FibreEnvelope (μ : Measure X) (g : E × X → ℝ) : Prop where
  /-- The envelope is not negative. -/
  nonneg : ∀ p, 0 ≤ g p
  /-- A common integrable bound near every point. -/
  around : ∀ x : E, ∃ (S : Set E) (H : X → ℝ), S ∈ 𝓝 x ∧ Integrable H μ ∧
    ∀ z ∈ S, ∀ y, g (z,y) ≤ H y
  /-- One bound for all integrals. -/
  mass : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ∃ H : X → ℝ, Integrable H μ ∧
    (∀ y, g (x,y) ≤ H y) ∧ (∫ y, H y ∂μ) ≤ M

namespace FibreEnvelope

/-- The integral over the second variable. -/
def marginal (μ : Measure X) (F : E × X → ℂ) (x : E) := ∫ y, F (x,y) ∂μ

variable (hg : FibreEnvelope μ g) {F : E × X → ℂ}
include hg

omit [FiniteDimensional ℝ E] in
/-- A function with this envelope is integrable along the fibres. -/
theorem integrable (hf : Enveloped g F) (x : E) : Integrable (fun y => F (x,y)) μ := by
  obtain ⟨C,hc⟩ := hf.exists_norm_le
  obtain ⟨_,_,h⟩ := hg.mass
  obtain ⟨H,hi,hh,_⟩ := h x
  exact (hi.const_mul |C|).mono'
    (hf.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall fun y => (hc (x,y)).trans (mul_le_mul (le_abs_self _) (hh y)
      (hg.nonneg _) (abs_nonneg _)))

/-- The integral can be differentiated under the integral. -/
theorem derivative (hf : Enveloped g F) (x : E) :
    DifferentiableAt ℝ (marginal μ F) x ∧
    ∀ v : E, fderiv ℝ (marginal μ F) x v =
      marginal μ (fun p => fderiv ℝ F p (v,0)) x := by
  let D := fun (z : E) y => (fderiv ℝ F (z,y)).comp (ContinuousLinearMap.inl ℝ E X)
  obtain ⟨B,hb⟩ := hf.exists_norm_fderiv_le
  obtain ⟨S,H,hs,hi,hh⟩ := hg.around x
  have hd (z : E) (hz : z ∈ S) (y : X) : ‖D z y‖ ≤ |B| * H y := by
    refine le_trans ?_ ((hb (z,y)).trans (mul_le_mul (le_abs_self _) (hh z hz y)
      (hg.nonneg _) (abs_nonneg _)))
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    simpa [D] using (fderiv ℝ F (z,y)).le_opNorm ((ContinuousLinearMap.inl ℝ E X) v)
  have hD : Integrable (D x) μ := by
    have hcont : Continuous (D x) :=
      ((hf.1.continuous_fderiv (by simp)).comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const
    exact (hi.const_mul |B|).mono' hcont.aestronglyMeasurable
      (.of_forall (hd x (mem_of_mem_nhds hs)))
  have h : HasFDerivAt (marginal μ F) (∫ y, D x y ∂μ) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z y => F (z,y))
      (F' := D) (bound := fun y => |B| * H y) hs ?_ (hg.integrable hf x) hD.aestronglyMeasurable
      (.of_forall fun y z hz => hd z hz y) (hi.const_mul _) ?_
    · exact .of_forall fun z => (hg.integrable hf z).aestronglyMeasurable
    · exact .of_forall fun y z _ => (hf.differentiable (z,y)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_left z y)
  refine ⟨h.differentiableAt,fun v => ?_⟩
  rw [h.fderiv,ContinuousLinearMap.integral_apply hD]
  rfl

/-- The integral is smooth. -/
theorem smooth (hf : Enveloped g F) : ContDiff ℝ (⊤ : ℕ∞) (marginal μ F) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing F with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (hg.derivative hf x).1.continuousAt)
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (hg.derivative hf x).1,by simp,fun v => ?_⟩
    simp_rw [fun x => (hg.derivative hf x).2 v]
    exact ih (hf.fderiv_apply (v,0))

omit [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X]
  [FiniteDimensional ℝ E] in
/-- An envelope for a measure is one for every smaller measure. -/
theorem mono {ν : Measure X} (hν : ν ≤ μ) : FibreEnvelope ν g where
  nonneg := hg.nonneg
  around x := by
    obtain ⟨S,H,hs,hi,h⟩ := hg.around x
    exact ⟨S,H,hs,hi.mono_measure hν,h⟩
  mass := by
    obtain ⟨M,hm,hM⟩ := hg.mass
    refine ⟨M,hm,fun x => ?_⟩
    obtain ⟨H,hi,hh,hu⟩ := hM x
    exact ⟨H,hi.mono_measure hν,hh,(integral_mono_measure hν
      (.of_forall fun y => (hg.nonneg _).trans (hh y)) hi).trans hu⟩

/-- **The integrals over the second variable** of a bounded set of functions are a bounded set of
functions, uniformly for all measures which are at most `μ`. -/
theorem integrate {a : ι → E × X → ℂ} (ha : UniformTests g a) {ν : ι → Measure X}
    (hν : ∀ i, ν i ≤ μ) : UniformTests 1 (fun i => marginal (ν i) (a i)) := by
  refine ⟨fun i => (hg.mono (hν i)).smooth (ha.each i),fun k => ?_⟩
  induction k generalizing ι with
  | zero =>
    obtain ⟨C,hc,h⟩ := ha.norm
    obtain ⟨M,hm,hM⟩ := hg.mass
    refine ⟨C*M,mul_nonneg hc hm,fun i x => ?_⟩
    obtain ⟨H,hi,hh,hu⟩ := hM x
    simp only [norm_iteratedFDeriv_zero,Pi.one_apply,mul_one,marginal]
    have ht := norm_integral_le_of_norm_le (f := fun y => a i (x,y))
      ((hi.mono_measure (hν i)).const_mul C)
      (.of_forall fun y => (h i (x,y)).trans (mul_le_mul_of_nonneg_left (hh y) hc))
    rw [integral_const_mul] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hu) hc)
    exact integral_mono_measure (hν i) (.of_forall fun y => (hg.nonneg _).trans (hh y)) hi
  | succ k ih =>
    let V := {v : E // ‖v‖ = 1}
    have hb := ha.directions (v := fun v : V => (v.val,(0 : X))) zero_le_one
      (fun v => by simp [v.prop])
    obtain ⟨C,hc,h⟩ := ih hb fun i => hν i.1
    refine ⟨C,hc,fun i x => ?_⟩
    let f := marginal (ν i) (a i)
    change ‖iteratedFDeriv ℝ (k+1) f x‖ ≤ _
    rw [← norm_iteratedFDeriv_fderiv,Pi.one_apply,mul_one]
    refine ContinuousMultilinearMap.opNorm_le_bound hc fun u => ?_
    refine ContinuousLinearMap.opNorm_le_of_unit_norm
      (mul_nonneg hc (Finset.prod_nonneg fun _ _ => norm_nonneg _)) fun v hv => ?_
    let L := ContinuousLinearMap.apply ℝ ℂ v
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) :=
      ((hg.mono (hν i)).smooth (ha.each i)).fderiv_right (by exact_mod_cast le_rfl)
    have he : L ∘ fderiv ℝ f = marginal (ν i) (fun p => fderiv ℝ (a i) p (v,0)) :=
      funext fun y => ((hg.mono (hν i)).derivative (ha.each i) y).2 v
    have he' : ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ f) x‖ ≤ C := by
      rw [he]
      simpa using h (i,⟨v,hv⟩) x
    have out := ((iteratedFDeriv ℝ k (L ∘ fderiv ℝ f) x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right he' (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    rw [L.iteratedFDeriv_comp_left hd.contDiffAt (by exact_mod_cast le_top)] at out
    exact out

/-- The integral has bounded derivatives. -/
theorem enveloped (hf : Enveloped g F) : Enveloped 1 (marginal μ F) :=
  (hg.integrate (UniformTests.of_one hg.nonneg hf) fun _ => le_rfl).each ()

/-- The integrals over arbitrary sets of the second variable are a bounded set of functions. -/
theorem restrict (hf : Enveloped g F) (R : ι → Set X) :
    UniformTests 1 (fun i => marginal (μ.restrict (R i)) F) :=
  hg.integrate (a := fun _ : ι => F) ⟨fun _ => hf.1,fun k => by
    obtain ⟨C,hC,h⟩ := (UniformTests.of_one hg.nonneg hf).2 k
    exact ⟨C,hC,fun _ => h ()⟩⟩ fun _ => Measure.restrict_le_self

end FibreEnvelope
end HTProof
end
