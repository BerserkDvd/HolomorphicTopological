module

public import HTProof.Universal.GraphShift
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The regulated propagator and its holomorphic derivatives

Layer U of `SPEC.md`, section 1. No graph and no field appears here. The mixed propagator
`𝒫 = K_t + dt ∧ p_t` depends on the holomorphic coordinates `x^a` only through the factor
`exp(-x·y)` with `y = x̄/t`. So the holomorphic derivative `∂/∂x^a` multiplies its coefficients by
`-y^a`, also under an integral over the time `t`. `Wick.mapCoeff_holWord` proves this for a word of
derivatives. It gives the derivatives of the propagator `P_ε^L = ∫_ε^L p_t dt` (`slabPropagator`)
and of `K_c`.
-/

@[expose] public section

namespace HTProof

open MeasureTheory Set

variable {H T : ℕ}

/-- **The propagator** `P_ε^L = ∫_ε^L p_t dt` of `SPEC.md`, section 1, between the scales `ε` and
`L`: a form on spacetime, given by its coefficient functions. In the files on Wick's theorem it has
the name `Wick.propagatorInt`. -/
noncomputable def slabPropagator (ε L : ℝ) : Form (Space H T) (Dir H T) :=
  Form.ofCoeff fun I x => ∫ t in Icc ε L, Form.coeff I propagatorP (x, t)

end HTProof

namespace HTProof.Wick

open Complex MeasureTheory Set

variable {H T : ℕ}

/-- **The propagator** `P_ε^L = ∫_ε^L p_t dt` of `SPEC.md`, section 1: another name of
`slabPropagator`, for the files on Wick's theorem. -/
noncomputable abbrev propagatorInt (ε L : ℝ) : Form (Space H T) (Dir H T) := slabPropagator ε L

/-- The holomorphic derivative `∂/∂x^a = (∂/∂Re x^a - i ∂/∂Im x^a) / 2` of a function on
spacetime. -/
noncomputable def holDeriv (a : Fin H) (f : Space H T → ℂ) (x : Space H T) : ℂ :=
  (fderiv ℝ f x (Pi.single a 1, 0) - I * fderiv ℝ f x (Pi.single a I, 0)) / 2

/-- The derivative `∂^w` along a word `w` in the indices of the holomorphic coordinates. -/
noncomputable def holWord (w : List (Fin H)) (f : Space H T → ℂ) : Space H T → ℂ :=
  w.foldr holDeriv f

/-- The functions of the position and the Schwinger time `t` which are continuously differentiable
for `t > 0` and which the holomorphic derivatives annihilate there. -/
noncomputable def antiHol (H T : ℕ) : Subalgebra ℂ (SpaceTime H T → ℂ) where
  carrier := {g | ∀ p : SpaceTime H T, 0 < p.2 →
    ContDiffAt ℝ 1 g p ∧ ∀ a, (stHol a).deriv () g p = 0}
  mul_mem' {f g} hf hg p hp := ⟨(hf p hp).1.mul (hg p hp).1, fun a =>
    ((stHol a).deriv_mul () ((hf p hp).1.differentiableAt one_ne_zero)
      ((hg p hp).1.differentiableAt one_ne_zero)).trans (by simp [(hf p hp).2, (hg p hp).2])⟩
  add_mem' {f g} hf hg p hp := ⟨(hf p hp).1.add (hg p hp).1, fun a => by
    rw [Frame.deriv_eq_symVec, fderiv_add ((hf p hp).1.differentiableAt one_ne_zero)
      ((hg p hp).1.differentiableAt one_ne_zero), Frame.symVec_add]
    exact (congrArg₂ (· + ·) ((hf p hp).2 a) ((hg p hp).2 a)).trans (add_zero _)⟩
  algebraMap_mem' c p _ := ⟨contDiffAt_const, fun a => (stHol a).deriv_const () c p⟩

theorem yCoord_mem (a : Fin H) : yCoord a ∈ antiHol H T := fun p hp =>
  ⟨(contDiffAt_yCoord a hp.ne').of_le (by norm_num), fun a' => by
    rw [Frame.deriv_eq_symVec, (hasFDerivAt_yCoord a hp.ne').fderiv, stHol_symVec_yD]⟩

theorem sCoord_mem (b : Fin T) : sCoord b ∈ antiHol H T := fun p hp =>
  ⟨(contDiffAt_sCoord b hp).of_le (by norm_num), fun a' => by
    rw [Frame.deriv_eq_symVec, (hasFDerivAt_sCoord b hp).fderiv, stHol_symVec_sD]⟩

theorem time_mem {g : ℝ → ℝ} (hg : ∀ t, 0 < t → ContDiffAt ℝ 1 g t) :
    (fun p : SpaceTime H T => (g p.2 : ℂ)) ∈ antiHol H T := fun p hp =>
  ⟨ofRealCLM.contDiff.contDiffAt.comp p ((hg p.2 hp).comp p contDiffAt_snd), fun a =>
    (Frame.deriv_of_hasFDerivAt _ _ (ofRealCLM.hasFDerivAt.comp p (((hg p.2 hp).differentiableAt
      one_ne_zero).hasFDerivAt.comp p hasFDerivAt_snd))).trans (by simp [stHol])⟩

theorem apply_prod_mem (L : List (Form (SpaceTime H T) (Dir H T)))
    (h : ∀ u ∈ L, ∀ l : Grassmann (Dir H T) →ₗ[ℂ] ℂ, (fun p => l (u p)) ∈ antiHol H T)
    (l : Grassmann (Dir H T) →ₗ[ℂ] ℂ) : (fun p => l (L.prod p)) ∈ antiHol H T := by
  induction L generalizing l with
  | nil => exact (antiHol H T).algebraMap_mem (l 1)
  | cons u L ih =>
    convert sum_mem fun I (_ : I ∈ Finset.univ) => mul_mem (h u List.mem_cons_self
      (Grassmann.coeff I)) (ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
        (l ∘ₗ LinearMap.mulLeft ℂ (Grassmann.monomial I))) using 1
    funext p
    rw [List.prod_cons, Pi.mul_apply, Form.eq_sum_coeff u p, Finset.sum_mul, map_sum]
    simp [Form.coeff]

/-- **A coefficient of the propagator** times functions `-y^a` is continuously differentiable for
`t > 0`, and the holomorphic derivative `∂/∂x^a` multiplies it by `-y^a`. The factor two is that of
the frame `stHol`. -/
theorem word_deriv (l : Grassmann (Dir H T) →ₗ[ℂ] ℂ) (w : List (Fin H)) {f : SpaceTime H T → ℂ}
    (hf : ∀ p, f p = (w.map fun a => -yCoord a p).prod * l (propagator p)) {p : SpaceTime H T}
    (hp : 0 < p.2) :
    ContDiffAt ℝ 1 f p ∧ ∀ a, (stHol a).deriv () f p = 2 * (-yCoord a p * f p) := by
  have ht : (fun p : SpaceTime H T => ((p.2⁻¹ : ℝ) : ℂ)) ∈ antiHol H T :=
    time_mem fun t ht => contDiffAt_id.inv ht.ne'
  have hs : (fun p : SpaceTime H T => (((Real.sqrt p.2)⁻¹ : ℝ) : ℂ)) ∈ antiHol H T :=
    time_mem fun t ht => (Real.contDiffAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne'
  have hc (c : ℂ) : (fun _ => c) ∈ antiHol H T := (antiHol H T).algebraMap_mem c
  have hy : (w.map fun a => -yCoord a).prod ∈ antiHol H T := list_prod_mem fun u hu => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
    exact neg_mem (yCoord_mem a)
  have hl : (fun p => l (propagatorForms.prod p)) ∈ antiHol H T := by
    refine apply_prod_mem _ (fun u hu l => ?_) l
    rcases List.mem_append.mp hu with h | h <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    · convert sub_mem (mul_mem ht (hc (l (Grassmann.θ (Dir.bar i)))))
        (mul_mem (mul_mem (yCoord_mem i) ht) (hc (l (Grassmann.θ Dir.time)))) using 1
      funext p
      simp only [dy, map_sub, map_smul, smul_eq_mul, Pi.sub_apply, Pi.mul_apply, yCoord, ofReal_inv]
      ring
    · convert sub_mem (mul_mem hs (hc (l (Grassmann.θ (Dir.real i)))))
        (mul_mem (mul_mem (sCoord_mem i) ht) (hc (l (Grassmann.θ Dir.time) / 2))) using 1
      funext p
      simp only [ds, map_sub, map_smul, smul_eq_mul, Pi.sub_apply, Pi.mul_apply, sCoord]
      push_cast
      ring
  obtain ⟨g, hg, rfl⟩ : ∃ g ∈ antiHol H T, f = fun p => weightAt 0 p * g p := by
    refine ⟨_, mul_mem hy hl, funext fun p => ?_⟩
    rw [hf, propagator_eq, Pi.mul_apply, Form.ofFun, ← Algebra.smul_def, map_smul]
    simp only [smul_eq_mul, Pi.mul_apply, Pi.list_prod_apply, List.map_map, Function.comp_def,
      Pi.neg_apply, weightAt, propagatorWeight, Pi.zero_apply, add_zero]
    ring
  have hd := hasFDerivAt_weightAt (0 : Fin H → ℂ) hp
  refine ⟨(contDiffAt_const.mul (((ContDiffAt.sum fun b _ => (sCoord_mem b p hp).1.pow 2).neg.sub
    (ContDiffAt.sum fun a _ => ((cx a).contDiff.contDiffAt.add contDiffAt_const).mul
      (yCoord_mem a p hp).1)).cexp)).mul (hg p hp).1, fun a => ?_⟩
  rw [Frame.deriv_mul _ _ hd.differentiableAt ((hg p hp).1.differentiableAt one_ne_zero),
    (hg p hp).2 a, Frame.deriv_eq_symVec, hd.fderiv, Frame.symVec_smul, Pi.smul_apply,
    stHol_symVec_weightAtD, smul_eq_mul]
  ring

section Integral

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {K : Set ℝ} (hK : IsCompact K) (h0 : ∀ t ∈ K, 0 < t)
  (hν : ν.restrict K = ν)
include hK h0 hν

/-- The holomorphic derivative goes under an integral over positive times. -/
theorem holDeriv_integral {f : SpaceTime H T → ℂ} (hf : ∀ p, 0 < p.2 → ContDiffAt ℝ 1 f p ∧
      ∀ a, (stHol a).deriv () f p = 2 * (-yCoord a p * f p)) (a : Fin H) (x : Space H T) :
    holDeriv a (fun x => ∫ t, f (x, t) ∂ν) x = ∫ t, -yCoord a (x, t) * f (x, t) ∂ν := by
  have hc : ContDiffOn ℝ 1 (Function.uncurry fun x t => f (x, t)) (univ ×ˢ K) := fun p hp =>
    (hf p (h0 _ hp.2)).1.contDiffWithinAt
  have hd := hasFDerivAt_integral_of_contDiffOn (μ := ν) (x₀ := x) Filter.univ_mem hK
    (measure_ne_top _ _) subset_rfl hc
  have hi : IntegrableOn (fun t => fderiv ℝ (fun y => f (y, t)) x) K ν :=
    ((hc.fderiv_left isOpen_univ (n := 0)).continuousOn.uncurry_left (f := fun y t =>
      fderiv ℝ (fun y => f (y, t)) y) x (mem_univ x)).integrableOn_compact hK
  have hi' (v : Space H T) := hi.apply_continuousLinearMap v
  have hv := ContinuousLinearMap.integral_apply hi
  rw [← hν, holDeriv, hd.fderiv, hv, hv, ← integral_const_mul, ← integral_sub (hi' _)
    ((hi' _).const_mul _), ← integral_div]
  refine setIntegral_congr_fun hK.measurableSet fun t ht => ?_
  obtain ⟨h1, h2⟩ := hf (x, t) (h0 t ht)
  have h3 : HasFDerivAt (fun y => f (y, t)) _ x :=
    .comp (g := f) x (h1.differentiableAt one_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_left x t)
  have h4 := h2 a
  rw [Frame.deriv, show (stHol a).re () = ((Pi.single a 1, 0), 0) from rfl, show (stHol a).im () =
    -(((Pi.single a I, 0), 0) : SpaceTime H T) by simp [stHol, Pi.single_neg], map_neg] at h4
  simp only [h3.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  linear_combination h4 / 2

theorem integrable_word (l : Grassmann (Dir H T) →ₗ[ℂ] ℂ) (w : List (Fin H)) (x : Space H T) :
    Integrable (fun t => (w.map fun a => -yCoord a (x, t)).prod * l (propagator (x, t))) ν := by
  rw [← hν]
  exact ContinuousOn.integrableOn_compact hK fun t ht => ((word_deriv l w (fun _ => rfl)
    (p := (x, t)) (h0 t ht)).1.continuousAt.comp (f := fun t => (x, t))
      (Continuous.prodMk_right x).continuousAt).continuousWithinAt

/-- **The derivatives of an integrated propagator.** On the propagator integrated over positive
times, a word of holomorphic derivatives is the product of the functions `-y^a` under the integral.
The constant linear map `A` takes `𝒫` to `p_t` or to `K_t`. -/
theorem mapCoeff_holWord (A : Grassmann (Dir H T) →ₗ[ℂ] Grassmann (Dir H T)) (w : List (Fin H))
    (x : Space H T) : Form.mapCoeff (holWord w)
        (fun x => Grassmann.integral ν fun t => A (propagator (x, t))) x =
      Grassmann.integral ν fun t =>
        (w.map fun a => -yCoord a (x, t)).prod • A (propagator (x, t)) := by
  change ∑ I : Finset (Dir H T), holWord w _ x • Grassmann.monomial I =
    ∑ I : Finset (Dir H T), _ • Grassmann.monomial I
  refine Finset.sum_congr rfl fun I _ => congrArg (· • Grassmann.monomial I) ?_
  simp only [map_smul, smul_eq_mul]
  rw [show (Form.coeff I fun x => Grassmann.integral ν fun t => A (propagator (x, t))) =
    fun x => ∫ t, Grassmann.coeff I (A (propagator (x, t))) ∂ν from
      funext fun x => Grassmann.coeff_integral _ _ _]
  induction w generalizing x with
  | nil => simp [holWord]
  | cons a w ih =>
    change holDeriv a (holWord w _) x = _
    simp only [funext ih, List.map_cons, List.prod_cons, mul_assoc]
    exact holDeriv_integral hK h0 hν (fun p hp => word_deriv (Grassmann.coeff I ∘ₗ A) w
      (fun _ => rfl) hp) a x

end Integral

end HTProof.Wick
