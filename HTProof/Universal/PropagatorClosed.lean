module

public import HTProof.Universal.Propagator
public import HTProof.Analysis.FormCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The mixed propagator is closed

Layer U. Statement U0(a) of `SPEC.md`, section 1, is proved here as `HTProof.u0a`, and the first
equation of U0(c) as `HTProof.u0c`.

The forms `dy^a` and `ds^b` of `Universal/Propagator.lean` are shown to be the differentials of the
functions `y^a` and `s^b` (`d_yCoord`, `d_sCoord`), hence closed. Their ordered product is then
closed, and the differential of the weight is a combination of the `dy^a` and `ds^b`, each of which
annihilates the product.
-/

@[expose] public section

namespace HTProof

open Complex

variable {H T : ℕ}

/-- A sum over all generators: the `dx̄^a`, then the `dx^ℝ_b`, then `dt`. -/
theorem sum_dir {M : Type*} [AddCommMonoid M] (g : Dir H T → M) :
    ∑ j, g j = ∑ a, g (Dir.bar a) + ∑ b, g (Dir.real b) + g Dir.time := by
  have e1 : ∑ j : Dir H T, g j = ∑ i : (Fin H ⊕ₗ Fin T) ⊕ Unit, g (toLex i) :=
    (Equiv.sum_comp toLex g).symm
  have e2 : ∑ i : Fin H ⊕ₗ Fin T, g (toLex (Sum.inl i))
      = ∑ i : Fin H ⊕ Fin T, g (toLex (Sum.inl (toLex i))) :=
    (Equiv.sum_comp toLex fun i => g (toLex (Sum.inl i))).symm
  rw [e1, Fintype.sum_sum_type, e2, Fintype.sum_sum_type]
  simp [Dir.bar, Dir.real, Dir.time]

@[simp] theorem frame_re_bar (a : Fin H) :
    (frame H T).re (Dir.bar a) = ((Pi.single a (1 / 2 : ℂ), 0), 0) := rfl

@[simp] theorem frame_im_bar (a : Fin H) :
    (frame H T).im (Dir.bar a) = ((Pi.single a (I / 2 : ℂ), 0), 0) := rfl

@[simp] theorem frame_re_real (b : Fin T) :
    (frame H T).re (Dir.real b) = ((0, Pi.single b (1 : ℝ)), 0) := rfl

@[simp] theorem frame_im_real (b : Fin T) : (frame H T).im (Dir.real b) = 0 := rfl

@[simp] theorem frame_re_time : (frame H T).re Dir.time = ((0, 0), 1) := rfl

@[simp] theorem frame_im_time : (frame H T).im (Dir.time : Dir H T) = 0 := rfl

/-- The holomorphic coordinate `x^a` as a continuous real-linear map. -/
noncomputable def cx (a : Fin H) : SpaceTime H T →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H => ℂ) a).comp
    ((ContinuousLinearMap.fst ℝ (Fin H → ℂ) (Fin T → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (Space H T) ℝ))

/-- The antiholomorphic coordinate `x̄^a` as a continuous real-linear map. -/
noncomputable def cxbar (a : Fin H) : SpaceTime H T →L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (cx a)

/-- The topological coordinate `x^ℝ_b`, with complex values, as a continuous real-linear map. -/
noncomputable def cr (b : Fin T) : SpaceTime H T →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) b).comp
    ((ContinuousLinearMap.snd ℝ (Fin H → ℂ) (Fin T → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (Space H T) ℝ)))

/-- The Schwinger time, with complex values, as a continuous real-linear map. -/
noncomputable def ct : SpaceTime H T →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ (Space H T) ℝ)

@[simp] theorem cx_apply (a : Fin H) (p : SpaceTime H T) : cx a p = p.1.1 a := rfl

@[simp] theorem cxbar_apply (a : Fin H) (p : SpaceTime H T) :
    cxbar a p = (starRingEnd ℂ) (p.1.1 a) := rfl

@[simp] theorem cr_apply (b : Fin T) (p : SpaceTime H T) : cr b p = (p.1.2 b : ℂ) := rfl

@[simp] theorem ct_apply (p : SpaceTime H T) : (ct p : ℂ) = (p.2 : ℂ) := rfl

/-- The symbol of a derivative: the one-form `∑ⱼ (f'(re j) + i f'(im j)) θⱼ`. -/
noncomputable def sym (f' : SpaceTime H T →L[ℝ] ℂ) : Grassmann (Dir H T) :=
  ∑ j, (f' ((frame H T).re j) + I * f' ((frame H T).im j)) • Grassmann.θ j

/-- The differential of a function is the symbol of its derivative. -/
theorem d_ofFun_eq_sym {f : SpaceTime H T → ℂ} {f' : SpaceTime H T →L[ℝ] ℂ}
    {p : SpaceTime H T} (h : HasFDerivAt f f' p) :
    Form.d (frame H T) (Form.ofFun f) p = sym f' := by
  rw [Form.d_ofFun _ h.differentiableAt]
  simp only [sym, Frame.deriv_of_hasFDerivAt _ _ h]

theorem sym_add (f' g' : SpaceTime H T →L[ℝ] ℂ) : sym (f' + g') = sym f' + sym g' := by
  simp only [sym, add_apply, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem sym_smul (z : ℂ) (f' : SpaceTime H T →L[ℝ] ℂ) : sym (z • f') = z • sym f' := by
  simp only [sym, smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem sym_cxbar (a : Fin H) :
    sym (cxbar a : SpaceTime H T →L[ℝ] ℂ) = Grassmann.θ (Dir.bar a) := by
  rw [sym, sum_dir]
  simp [Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
    have h : (2⁻¹ : ℂ) + I * (-I / 2) = 1 := by
      linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    simp only [ite_true, map_inv₀, map_div₀, Complex.conj_I, h2, h, one_smul]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem sym_cx (a : Fin H) : sym (cx a : SpaceTime H T →L[ℝ] ℂ) = 0 := by
  rw [sym, sum_dir]
  simp [Pi.single_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : a = x
  · have h0 : (2⁻¹ : ℂ) + I * (I / 2) = 0 := by linear_combination (1 / 2 : ℂ) * Complex.I_sq
    simp [h, h0]
  · simp [h]

theorem sym_cr (b : Fin T) :
    sym (cr b : SpaceTime H T →L[ℝ] ℂ) = Grassmann.θ (Dir.real b) := by
  rw [sym, sum_dir]
  simp [Pi.single_apply]

theorem sym_ct : sym (ct : SpaceTime H T →L[ℝ] ℂ) = Grassmann.θ Dir.time := by
  rw [sym, sum_dir]
  simp

/-- The derivative of the function `y^a` at `p`. -/
noncomputable def yD (a : Fin H) (p : SpaceTime H T) : SpaceTime H T →L[ℝ] ℂ :=
  (starRingEnd ℂ) (p.1.1 a) • ((-((p.2 : ℂ) ^ 2)⁻¹) • (ct : SpaceTime H T →L[ℝ] ℂ))
    + (p.2 : ℂ)⁻¹ • cxbar a

/-- The derivative of the function `s^b` at `p`. -/
noncomputable def sD (b : Fin T) (p : SpaceTime H T) : SpaceTime H T →L[ℝ] ℂ :=
  (p.1.2 b : ℂ) • (((-(1 / (2 * Real.sqrt p.2)) / Real.sqrt p.2 ^ 2 : ℝ) : ℂ)
      • (ct : SpaceTime H T →L[ℝ] ℂ))
    + (((Real.sqrt p.2)⁻¹ : ℝ) : ℂ) • cr b

/-- The derivative of `y^a = x̄^a / t` where `t ≠ 0`. -/
theorem hasFDerivAt_yCoord (a : Fin H) {p : SpaceTime H T} (hp : p.2 ≠ 0) :
    HasFDerivAt (yCoord a) (yD a p) p := by
  have hne : (ct p : ℂ) ≠ 0 := by simpa using hp
  have hinv : HasFDerivAt (fun q : SpaceTime H T => (ct q)⁻¹)
      ((-((ct p) ^ 2)⁻¹) • (ct : SpaceTime H T →L[ℝ] ℂ)) p :=
    (hasDerivAt_inv hne).comp_hasFDerivAt p ct.hasFDerivAt
  have hmul := (cxbar a).hasFDerivAt.mul hinv
  have hfun : yCoord a = fun q : SpaceTime H T => cxbar a q * (ct q)⁻¹ := by
    funext q
    simp [yCoord, div_eq_mul_inv]
  rw [hfun]
  exact hmul

/-- The symbol of the derivative of `y^a` is the form `dy^a`. -/
theorem sym_yD (a : Fin H) (p : SpaceTime H T) : sym (yD a p) = dy a p := by
  rw [yD, sym_add, sym_smul, sym_smul, sym_smul, sym_ct, sym_cxbar]
  simp only [dy]
  rw [smul_smul, add_comm, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- The form `dy^a` is the differential of the function `y^a`, where `t ≠ 0`. -/
theorem d_yCoord (a : Fin H) {p : SpaceTime H T} (hp : p.2 ≠ 0) :
    Form.d (frame H T) (Form.ofFun (yCoord a)) p = dy a p := by
  rw [d_ofFun_eq_sym (hasFDerivAt_yCoord a hp), sym_yD]

/-- The derivative of `s^b = x^ℝ_b / √t` where `t > 0`. -/
theorem hasFDerivAt_sCoord (b : Fin T) {p : SpaceTime H T} (hp : 0 < p.2) :
    HasFDerivAt (sCoord b) (sD b p) p := by
  have hs : Real.sqrt p.2 ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have h1 : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹)
      (-(1 / (2 * Real.sqrt p.2)) / Real.sqrt p.2 ^ 2) p.2 :=
    (Real.hasDerivAt_sqrt hp.ne').fun_inv hs
  have h2 : HasFDerivAt (fun q : SpaceTime H T => (Real.sqrt q.2)⁻¹)
      ((-(1 / (2 * Real.sqrt p.2)) / Real.sqrt p.2 ^ 2)
        • ContinuousLinearMap.snd ℝ (Space H T) ℝ) p :=
    h1.comp_hasFDerivAt p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : SpaceTime H T => (((Real.sqrt q.2)⁻¹ : ℝ) : ℂ))
      (((-(1 / (2 * Real.sqrt p.2)) / Real.sqrt p.2 ^ 2 : ℝ) : ℂ)
        • (ct : SpaceTime H T →L[ℝ] ℂ)) p := by
    have hc : ∀ c : ℝ, Complex.ofRealCLM.comp (c • ContinuousLinearMap.snd ℝ (Space H T) ℝ)
        = (c : ℂ) • (ct : SpaceTime H T →L[ℝ] ℂ) := by
      intro c
      refine ContinuousLinearMap.ext fun v => ?_
      simp [ct]
    have h := Complex.ofRealCLM.hasFDerivAt.comp p h2
    rw [hc] at h
    exact h
  have hmul := (cr b).hasFDerivAt.mul h3
  have hfun : sCoord b
      = fun q : SpaceTime H T => cr b q * (((Real.sqrt q.2)⁻¹ : ℝ) : ℂ) := by
    funext q
    simp [sCoord, div_eq_mul_inv]
  rw [hfun]
  exact hmul

/-- The symbol of the derivative of `s^b` is the form `ds^b`, where `t > 0`. -/
theorem sym_sD (b : Fin T) {p : SpaceTime H T} (hp : 0 < p.2) : sym (sD b p) = ds b p := by
  rw [sD, sym_add, sym_smul, sym_smul, sym_smul, sym_ct, sym_cr]
  simp only [ds]
  rw [smul_smul, add_comm, sub_eq_add_neg, ← neg_smul]
  congr 2
  have hs : Real.sqrt p.2 ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsq : Real.sqrt p.2 ^ 2 = p.2 := Real.sq_sqrt hp.le
  rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]
  congr 1
  rw [hsq]
  field_simp

/-- The form `ds^b` is the differential of the function `s^b`, where `t > 0`. -/
theorem d_sCoord (b : Fin T) {p : SpaceTime H T} (hp : 0 < p.2) :
    Form.d (frame H T) (Form.ofFun (sCoord b)) p = ds b p := by
  rw [d_ofFun_eq_sym (hasFDerivAt_sCoord b hp), sym_sD b hp]

/-- The function `y^a = x̄^a/t` is twice continuously differentiable where `t ≠ 0`. -/
theorem contDiffAt_yCoord (a : Fin H) {p : SpaceTime H T} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ 2 (yCoord a) p := by
  have hne : (ct p : ℂ) ≠ 0 := by simpa using hp
  have h : ContDiffAt ℝ 2 (fun q : SpaceTime H T => cxbar a q * (ct q)⁻¹) p :=
    (cxbar a).contDiff.contDiffAt.mul (ct.contDiff.contDiffAt.inv hne)
  have hfun : yCoord a = fun q : SpaceTime H T => cxbar a q * (ct q)⁻¹ := by
    funext q
    simp [yCoord, div_eq_mul_inv]
  rw [hfun]
  exact h

/-- The function `s^b = x^ℝ_b/√t` is twice continuously differentiable where `t > 0`. -/
theorem contDiffAt_sCoord (b : Fin T) {p : SpaceTime H T} (hp : 0 < p.2) :
    ContDiffAt ℝ 2 (sCoord b) p := by
  have hb : ContDiffAt ℝ 2 (fun q : SpaceTime H T => q.1.2 b) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) b).comp
      ((ContinuousLinearMap.snd ℝ (Fin H → ℂ) (Fin T → ℝ)).comp
        (ContinuousLinearMap.fst ℝ (Space H T) ℝ))).contDiff.contDiffAt
  have ht : ContDiffAt ℝ 2 (fun q : SpaceTime H T => Real.sqrt q.2) p :=
    contDiffAt_snd.sqrt hp.ne'
  have h1 : ContDiffAt ℝ 2 (fun q : SpaceTime H T => q.1.2 b / Real.sqrt q.2) p :=
    hb.div ht (Real.sqrt_pos.mpr hp).ne'
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p h1

/-- The form `dy^a` near a point with `t ≠ 0`: differentiable coefficients, the image of a
vector, and closed. -/
theorem dy_facts (a : Fin H) {p : SpaceTime H T} (hp : p.2 ≠ 0) :
    Form.DiffAt (dy a) p ∧ (∃ v, dy a p = ExteriorAlgebra.ι ℂ v)
      ∧ Form.d (frame H T) (dy a) p = 0 := by
  have hc := contDiffAt_yCoord a hp
  have hopen : ∀ᶠ q : SpaceTime H T in nhds p, q.2 ≠ 0 :=
    continuous_snd.continuousAt.eventually_ne hp
  have he : dy a =ᶠ[nhds p] Form.d (frame H T) (Form.ofFun (yCoord a)) :=
    hopen.mono fun q hq => (d_yCoord a hq).symm
  refine ⟨Form.diffAt_congr he (Form.diffAt_d_ofFun _ hc), ?_, ?_⟩
  · exact Grassmann.smul_θ_sub_smul_θ _ _ _ _
  · rw [Form.d_congr _ he]
    exact Form.d_d_ofFun _ hc

/-- The form `ds^b` near a point with `t > 0`: differentiable coefficients, the image of a
vector, and closed. -/
theorem ds_facts (b : Fin T) {p : SpaceTime H T} (hp : 0 < p.2) :
    Form.DiffAt (ds b) p ∧ (∃ v, ds b p = ExteriorAlgebra.ι ℂ v)
      ∧ Form.d (frame H T) (ds b) p = 0 := by
  have hc := contDiffAt_sCoord b hp
  have hopen : ∀ᶠ q : SpaceTime H T in nhds p, 0 < q.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds hp)
  have he : ds b =ᶠ[nhds p] Form.d (frame H T) (Form.ofFun (sCoord b)) :=
    hopen.mono fun q hq => (d_sCoord b hq).symm
  refine ⟨Form.diffAt_congr he (Form.diffAt_d_ofFun _ hc), ?_, ?_⟩
  · exact Grassmann.smul_θ_sub_smul_θ _ _ _ _
  · rw [Form.d_congr _ he]
    exact Form.d_d_ofFun _ hc

theorem sym_zero : sym (0 : SpaceTime H T →L[ℝ] ℂ) = 0 := by
  simp [sym]

theorem sym_neg (f' : SpaceTime H T →L[ℝ] ℂ) : sym (-f') = -sym f' := by
  simp only [sym, neg_apply, ← Finset.sum_neg_distrib, ← neg_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem sym_sub (f' g' : SpaceTime H T →L[ℝ] ℂ) : sym (f' - g') = sym f' - sym g' := by
  rw [sub_eq_add_neg, sym_add, sym_neg, sub_eq_add_neg]

theorem sym_sum {κ : Type*} (s : Finset κ) (f : κ → SpaceTime H T →L[ℝ] ℂ) :
    sym (∑ k ∈ s, f k) = ∑ k ∈ s, sym (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sym_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, sym_add, ih]

/-- The exponent `-s·s - x·y` of the weight of the mixed propagator. -/
noncomputable def weightExponent (q : SpaceTime H T) : ℂ :=
  -(∑ b, sCoord b q ^ 2) - ∑ a, q.1.1 a * yCoord a q

/-- The derivative of the exponent at `p`. -/
noncomputable def weightExponentD (p : SpaceTime H T) : SpaceTime H T →L[ℝ] ℂ :=
  -(∑ b, (sCoord b p • sD b p + sCoord b p • sD b p))
    - ∑ a, (p.1.1 a • yD a p + yCoord a p • cx a)

theorem hasFDerivAt_weightExponent {p : SpaceTime H T} (hp : 0 < p.2) :
    HasFDerivAt (weightExponent (H := H) (T := T)) (weightExponentD p) p := by
  have h1 : HasFDerivAt (fun q : SpaceTime H T => ∑ b, sCoord b q ^ 2)
      (∑ b, (sCoord b p • sD b p + sCoord b p • sD b p)) p := by
    refine HasFDerivAt.fun_sum fun b _ => ?_
    have hs := hasFDerivAt_sCoord b hp
    have h : HasFDerivAt (fun q : SpaceTime H T => sCoord b q * sCoord b q)
        (sCoord b p • sD b p + sCoord b p • sD b p) p := hs.mul hs
    have hfun : (fun q : SpaceTime H T => sCoord b q ^ 2)
        = fun q => sCoord b q * sCoord b q := by
      funext q
      exact pow_two _
    rw [hfun]
    exact h
  have h2 : HasFDerivAt (fun q : SpaceTime H T => ∑ a, q.1.1 a * yCoord a q)
      (∑ a, (p.1.1 a • yD a p + yCoord a p • cx a)) p := by
    refine HasFDerivAt.fun_sum fun a _ => ?_
    exact (cx a).hasFDerivAt.mul (hasFDerivAt_yCoord a hp.ne')
  exact h1.neg.sub h2

/-- The derivative of the weight of the mixed propagator, where `t > 0`. -/
theorem hasFDerivAt_weight {p : SpaceTime H T} (hp : 0 < p.2) :
    HasFDerivAt (propagatorWeight (H := H) (T := T)) (propagatorWeight p • weightExponentD p)
      p := by
  have h := ((hasFDerivAt_weightExponent hp).cexp).const_mul
    ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ)
  have hD : ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ)
      • (exp (weightExponent p) • weightExponentD p) = propagatorWeight p • weightExponentD p := by
    rw [smul_smul]
    rfl
  rw [← hD]
  exact h

theorem sym_weightExponentD {p : SpaceTime H T} (hp : 0 < p.2) :
    sym (weightExponentD p)
      = -(∑ b, (sCoord b p • ds b p + sCoord b p • ds b p)) - ∑ a, p.1.1 a • dy a p := by
  rw [weightExponentD, sym_sub, sym_neg, sym_sum, sym_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sym_add, sym_smul, sym_sD b hp]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [sym_add, sym_smul, sym_smul, sym_yD, sym_cx, smul_zero, add_zero]

/-- The one-forms whose ordered product, times the weight, is the mixed propagator. -/
noncomputable def propagatorForms : List (Form (SpaceTime H T) (Dir H T)) :=
  List.ofFn (fun a => dy a) ++ List.ofFn (fun b => ds b)

/-- The mixed propagator is its weight times the ordered product of the one-forms. -/
theorem propagator_eq : (propagator : Form (SpaceTime H T) (Dir H T))
    = Form.ofFun propagatorWeight * propagatorForms.prod := by
  funext q
  simp only [propagator, propagatorForms, Pi.mul_apply, Form.ofFun, List.prod_append,
    Pi.list_prod_apply, List.map_ofFn, Algebra.smul_def, Function.comp_def]

/-- Each of the one-forms times their ordered product vanishes. -/
theorem mul_forms_eq_zero {p : SpaceTime H T} (hp : 0 < p.2) :
    (∀ a, dy a p * (propagatorForms (H := H) (T := T)).prod p = 0)
      ∧ ∀ b, ds b p * (propagatorForms (H := H) (T := T)).prod p = 0 := by
  choose vy hvy using fun a => (dy_facts (H := H) (T := T) a (p := p) hp.ne').2.1
  choose vs hvs using fun b => (ds_facts (H := H) (T := T) b hp).2.1
  have happ : (fun i : Fin (H + T) => ExteriorAlgebra.ι ℂ (Fin.append vy vs i))
      = Fin.append (fun a => ExteriorAlgebra.ι ℂ (vy a)) (fun b => ExteriorAlgebra.ι ℂ (vs b)) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  have hprod : (propagatorForms (H := H) (T := T)).prod p
      = (List.ofFn fun i : Fin (H + T) => ExteriorAlgebra.ι ℂ (Fin.append vy vs i)).prod := by
    rw [happ, List.ofFn_fin_append, List.prod_append]
    simp only [propagatorForms, Pi.list_prod_apply, List.map_append, List.prod_append,
      List.map_ofFn, Function.comp_def, hvy, hvs]
  constructor
  · intro a
    rw [hprod, hvy a]
    have h := ExteriorAlgebra.ι_mul_prod_list (R := ℂ) (Fin.append vy vs) (Fin.castAdd T a)
    rwa [Fin.append_left] at h
  · intro b
    rw [hprod, hvs b]
    have h := ExteriorAlgebra.ι_mul_prod_list (R := ℂ) (Fin.append vy vs) (Fin.natAdd H b)
    rwa [Fin.append_right] at h

/-- The ordered product of the one-forms has differentiable coefficients and is closed, where
`t > 0`. -/
theorem propagatorForms_facts {p : SpaceTime H T} (hp : 0 < p.2) :
    Form.DiffAt (propagatorForms (H := H) (T := T)).prod p
      ∧ Form.d (frame H T) (propagatorForms (H := H) (T := T)).prod p = 0 := by
  have hL : ∀ u ∈ (propagatorForms : List (Form (SpaceTime H T) (Dir H T))),
      Form.DiffAt u p ∧ (∃ v, u p = ExteriorAlgebra.ι ℂ v) ∧ Form.d (frame H T) u p = 0 := by
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · rw [List.mem_ofFn] at h
      obtain ⟨a, rfl⟩ := h
      exact dy_facts a hp.ne'
    · rw [List.mem_ofFn] at h
      obtain ⟨b, rfl⟩ := h
      exact ds_facts b hp
  exact Form.d_list_prod_eq_zero (frame H T) _ hL

/-- The mixed propagator has differentiable coefficients where `t > 0`. -/
theorem diffAt_propagator {p : SpaceTime H T} (hp : 0 < p.2) :
    Form.DiffAt (propagator : Form (SpaceTime H T) (Dir H T)) p := by
  rw [propagator_eq]
  exact Form.diffAt_mul (Form.diffAt_ofFun (hasFDerivAt_weight hp).differentiableAt)
    (propagatorForms_facts hp).1

/-- Statement U0(a) of `SPEC.md`: the mixed propagator is closed at positive Schwinger time. -/
theorem u0a (H T : ℕ) : U0a H T := by
  intro p hp
  obtain ⟨hAd, hAc⟩ := propagatorForms_facts (H := H) (T := T) hp
  obtain ⟨hy0, hs0⟩ := mul_forms_eq_zero (H := H) (T := T) hp
  rw [propagator_eq, Form.d_ofFun_mul _ (hasFDerivAt_weight hp).differentiableAt hAd, hAc,
    smul_zero, add_zero, d_ofFun_eq_sym (hasFDerivAt_weight hp), sym_smul,
    sym_weightExponentD hp]
  simp only [smul_mul_assoc, sub_mul, neg_mul, Finset.sum_mul, add_mul, hy0, hs0, smul_zero,
    add_zero, Finset.sum_const_zero, neg_zero, sub_zero]

/-- The first equation of statement U0(c) of `SPEC.md`: `𝐝 p_t = ∂_t K_t` at positive Schwinger
time. It follows from U0(a) by contraction with `dt`. -/
theorem u0c (H T : ℕ) : U0c H T := by
  intro p hp
  have hd := diffAt_propagator (H := H) (T := T) hp
  have hP : Form.DiffAt (propagatorP : Form (SpaceTime H T) (Dir H T)) p :=
    Form.diffAt_linear (Grassmann.contract Dir.time) hd
  have hθP : Form.DiffAt
      (fun q : SpaceTime H T => LinearMap.mulLeft ℂ (Grassmann.θ (Dir.time : Dir H T))
        (propagatorP q)) p :=
    Form.diffAt_linear _ hP
  -- the derivatives of `p_t` and of `dt ∧ p_t`
  have hDP : ∀ j : Dir H T, Form.mapCoeff ((frame H T).deriv j) propagatorP p
      = Grassmann.contract Dir.time (Form.mapCoeff ((frame H T).deriv j) propagator p) :=
    fun j => Form.mapCoeff_deriv_linear _ j (Grassmann.contract Dir.time) hd
  have hDθP : Form.mapCoeff ((frame H T).deriv Dir.time)
      (fun q : SpaceTime H T => LinearMap.mulLeft ℂ (Grassmann.θ (Dir.time : Dir H T))
        (propagatorP q)) p
      = Grassmann.θ Dir.time * Form.mapCoeff ((frame H T).deriv Dir.time) propagatorP p :=
    Form.mapCoeff_deriv_linear _ _ (LinearMap.mulLeft ℂ (Grassmann.θ Dir.time)) hP
  have hK : (propagatorK : Form (SpaceTime H T) (Dir H T))
      = propagator - fun q : SpaceTime H T =>
          LinearMap.mulLeft ℂ (Grassmann.θ (Dir.time : Dir H T)) (propagatorP q) := rfl
  -- contract `d 𝒫 = 0` with `dt`
  have h0 : Form.d (frame H T) propagator p = 0 := u0a H T p hp
  have h1 := congrArg (Grassmann.contract (Dir.time : Dir H T)) h0
  rw [map_zero] at h1
  have hterm : ∀ j : Dir H T, Grassmann.contract Dir.time
        (Grassmann.θ j * Form.mapCoeff ((frame H T).deriv j) propagator p)
      = (if j = Dir.time then (1 : ℂ) else 0)
          • Form.mapCoeff ((frame H T).deriv j) propagator p
        - Grassmann.θ j * Form.mapCoeff ((frame H T).deriv j) propagatorP p := by
    intro j
    rw [hDP j]
    simp only [Grassmann.contract, Grassmann.θ]
    rw [CliffordAlgebra.contractLeft_ι_mul]
    congr 2
    simp [Pi.single_apply, eq_comm]
  simp only [Form.d, Form.dOn, map_sum, hterm, Finset.sum_sub_distrib, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  -- split the sum over all generators
  have hsplit : ∑ j, Grassmann.θ j * Form.mapCoeff ((frame H T).deriv j) propagatorP p
      = Form.dOn (frame H T) Dir.space propagatorP p
        + Grassmann.θ Dir.time
          * Form.mapCoeff ((frame H T).deriv Dir.time) propagatorP p := by
    simp only [Form.dOn, Dir.space]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  rw [hsplit] at h1
  rw [hK, Form.mapCoeff_deriv_sub _ _ hd hθP, hDθP]
  have h2 := sub_eq_zero.mp h1
  rw [h2]
  abel

end HTProof
