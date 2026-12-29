module

public import HTProof.Universal.GraphIntegral
public import HTProof.Analysis.Enveloped
public import HTProof.Analysis.FormCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The differential of test data is test data

Layer U of `SPEC.md`, section 3.2. No field appears here.

`IsTestData.d`: if `a` is a test form on the positions, so is `𝐝a`. The coefficients of `𝐝a`
are finite combinations of first derivatives of the coefficients of `a` (`Form.coeff_d`), which
are smooth with all derivatives bounded (`BoundedDerivs`), and `𝐝a` vanishes where `a`
vanishes on an open set.
-/

@[expose] public section

namespace HTProof

/-- The coefficient functions of the differential of a form. -/
theorem Form.coeff_d {E J : Type*} [LinearOrder J] [Fintype J] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Frame E J) (ω : Form E J) (K : Finset J) :
    Form.coeff K (Form.d F ω) = fun x => ∑ j, ∑ I,
      Grassmann.coeff K (Grassmann.θ j * Grassmann.monomial I)
        * F.deriv j (Form.coeff I ω) x := by
  funext x
  simp only [Form.coeff, Form.d, Form.dOn, Form.mapCoeff, Form.ofCoeff, map_sum,
    Finset.mul_sum, mul_smul_comm, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun I _ => ?_
  ring

/-- A function which is smooth with all derivatives bounded. -/
def BoundedDerivs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C

/-- A function with the envelope one has bounded derivatives. -/
theorem Enveloped.boundedDerivs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℂ}
    (hg : Enveloped (fun _ => 1) g) : BoundedDerivs g :=
  ⟨hg.1, by simpa only [mul_one] using hg.2⟩

namespace BoundedDerivs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ}

/-- A function with bounded derivatives has the envelope one. -/
theorem enveloped (hg : BoundedDerivs g) : Enveloped (fun _ => 1) g :=
  ⟨hg.1, by simpa only [mul_one] using hg.2⟩

theorem contDiffAt (hg : BoundedDerivs g) (k : ℕ) (x : E) : ContDiffAt ℝ k g x :=
  hg.1.contDiffAt.of_le (by exact_mod_cast le_top)

theorem zero : BoundedDerivs (fun _ : E => (0 : ℂ)) :=
  ⟨contDiff_const, fun k => ⟨0, fun x => by
    have h : iteratedFDeriv ℝ k (fun y : E => (0 : ℂ) • (0 : ℂ)) x
        = (0 : ℂ) • iteratedFDeriv ℝ k (fun _ : E => (0 : ℂ)) x :=
      iteratedFDeriv_const_smul_apply' contDiff_const.contDiffAt
    simp only [zero_smul] at h
    rw [h, norm_zero]⟩⟩

theorem add (hf : BoundedDerivs f) (hg : BoundedDerivs g) :
    BoundedDerivs (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  obtain ⟨C', hC'⟩ := hg.2 k
  refine ⟨C + C', fun x => ?_⟩
  have h : iteratedFDeriv ℝ k (fun x => f x + g x) x
      = iteratedFDeriv ℝ k f x + iteratedFDeriv ℝ k g x :=
    iteratedFDeriv_add_apply (hf.contDiffAt k x) (hg.contDiffAt k x)
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (hC x) (hC' x))

theorem const_mul (hg : BoundedDerivs g) (c : ℂ) : BoundedDerivs (fun x => c * g x) := by
  refine ⟨contDiff_const.mul hg.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hg.2 k
  refine ⟨‖c‖ * C, fun x => ?_⟩
  have hfun : (fun x => c * g x) = fun x => c • g x :=
    funext fun x => (smul_eq_mul c (g x)).symm
  have h : iteratedFDeriv ℝ k (fun x => c • g x) x = c • iteratedFDeriv ℝ k g x :=
    iteratedFDeriv_const_smul_apply' (hg.contDiffAt k x)
  rw [hfun, h, norm_smul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

theorem sum {κ : Type*} (s : Finset κ) (F : κ → E → ℂ) (h : ∀ i ∈ s, BoundedDerivs (F i)) :
    BoundedDerivs (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : BoundedDerivs (fun _ : E => (0 : ℂ)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A directional derivative of a function with bounded derivatives. -/
theorem fderiv_apply (hg : BoundedDerivs g) (v : E) :
    BoundedDerivs (fun x => fderiv ℝ g x v) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.1.fderiv_right (by exact_mod_cast le_rfl)
  refine ⟨hd.clm_apply contDiff_const, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hg.2 (k + 1)
  refine ⟨‖v‖ * C, fun x => ?_⟩
  have h := norm_iteratedFDeriv_clm_apply_const (c := v) (n := k) (hd.contDiffAt (x := x))
    (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))

/-- The derivative along a direction of a frame. -/
theorem frameDeriv {J : Type*} (hg : BoundedDerivs g) (F : Frame E J) (j : J) :
    BoundedDerivs (F.deriv j g) :=
  (hg.fderiv_apply (F.re j)).add ((hg.fderiv_apply (F.im j)).const_mul Complex.I)

end BoundedDerivs

variable {n H T : ℕ}

/-- **The differential of test data is test data.** -/
theorem IsTestData.d {a : Form (Fin n → Space H T) (PosDir n H T)} (ha : IsTestData a) :
    IsTestData (Form.d (posFrame n H T) a) := by
  obtain ⟨hsmooth, hbdd, v₀, Kc, hKc, hsupp⟩ := ha
  have hBD : ∀ K, BoundedDerivs (Form.coeff K (Form.d (posFrame n H T) a)) := by
    intro K
    rw [Form.coeff_d]
    exact BoundedDerivs.sum _ _ fun j _ => BoundedDerivs.sum _ _ fun I _ =>
      (BoundedDerivs.frameDeriv ⟨hsmooth I, hbdd I⟩ (posFrame n H T) j).const_mul _
  refine ⟨fun K => (hBD K).1, fun K => (hBD K).2, v₀, Kc, hKc, fun x hx => ?_⟩
  have hopen : IsOpen ((fun y : Fin n → Space H T => y v₀) ⁻¹' Kcᶜ) :=
    hKc.isClosed.isOpen_compl.preimage (continuous_apply v₀)
  have hzero : ∀ I, Form.coeff I a =ᶠ[nhds x] fun _ => 0 := fun I => by
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp only [Form.coeff, hsupp y hy, map_zero]
  have hderiv : ∀ j I, (posFrame n H T).deriv j (Form.coeff I a) x = 0 := by
    intro j I
    simp only [Frame.deriv, (hzero I).fderiv_eq]
    simp
  simp only [Form.d, Form.dOn, Form.mapCoeff, Form.ofCoeff, hderiv, zero_smul,
    Finset.sum_const_zero, mul_zero]

end HTProof
