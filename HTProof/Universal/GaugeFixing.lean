module

public import HTProof.Universal.PropagatorRadial

/-!
# Flat gauge fixing in the HT conventions

The gauge-fixing differential uses holomorphic differentiation and
one quarter of the topological real derivative, followed by the
respective left exterior contractions. These constants are fixed
by the Gaussian in U0, not by a separate convention for its kernel.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Complex Grassmann
open scoped Classical

variable {H T : ℕ}

/-- The holomorphic derivative, and the quarter of the real derivative
that matches the real heat coordinates (x/\sqrt t) of U0. -/
def gaugeFrame (H T : ℕ) : Frame (Space H T) (Fin H ⊕ Fin T) where
  re
    | .inl a => (Pi.single a (1/2 : ℂ),0)
    | .inr b => (0,Pi.single b (1/4 : ℝ))
  im
    | .inl a => (Pi.single a (-Complex.I/2),0)
    | .inr _ => 0

def spaceCx (a : Fin H) : Space H T →L[ℝ] ℂ :=
  (cx a).comp (ContinuousLinearMap.inl ℝ (Space H T) ℝ)

def spaceCxbar (a : Fin H) : Space H T →L[ℝ] ℂ :=
  (cxbar a).comp (ContinuousLinearMap.inl ℝ (Space H T) ℝ)

def spaceCr (b : Fin T) : Space H T →L[ℝ] ℂ :=
  (cr b).comp (ContinuousLinearMap.inl ℝ (Space H T) ℝ)

@[simp] theorem spaceCx_apply (a : Fin H) (x : Space H T) : spaceCx a x = x.1 a := rfl
@[simp] theorem spaceCxbar_apply (a : Fin H) (x : Space H T) :
    spaceCxbar a x = starRingEnd ℂ (x.1 a) := rfl
@[simp] theorem spaceCr_apply (b : Fin T) (x : Space H T) : spaceCr b x = x.2 b := rfl

theorem gauge_deriv_hol (a a' : Fin H) (x : Space H T) :
    (gaugeFrame H T).deriv (.inl a) (spaceCx a') x = if a' = a then 1 else 0 := by
  rw [Frame.deriv_of_hasFDerivAt _ _ (spaceCx a').hasFDerivAt]
  simp only [gaugeFrame,spaceCx_apply,Pi.single_apply]
  split_ifs with h
  · linear_combination (-(1/2 : ℂ)) * Complex.I_sq
  · simp

theorem gauge_deriv_bar (a a' : Fin H) (x : Space H T) :
    (gaugeFrame H T).deriv (.inl a) (spaceCxbar a') x = 0 := by
  rw [Frame.deriv_of_hasFDerivAt _ _ (spaceCxbar a').hasFDerivAt]
  simp only [gaugeFrame,spaceCxbar_apply,Pi.single_apply]
  split_ifs with h
  · simp only [map_div₀,map_one,map_ofNat,map_neg,Complex.conj_I,neg_neg]
    linear_combination (1/2 : ℂ) * Complex.I_sq
  · simp

theorem gauge_deriv_hol_real (a : Fin H) (b : Fin T) (x : Space H T) :
    (gaugeFrame H T).deriv (.inl a) (spaceCr b) x = 0 := by
  rw [Frame.deriv_of_hasFDerivAt _ _ (spaceCr b).hasFDerivAt]
  simp [gaugeFrame]

theorem gauge_deriv_real_hol (a : Fin H) (b : Fin T) (x : Space H T) :
    (gaugeFrame H T).deriv (.inr b) (spaceCx a) x = 0 := by
  rw [Frame.deriv_of_hasFDerivAt _ _ (spaceCx a).hasFDerivAt]
  simp [gaugeFrame]

theorem gauge_deriv_real_bar (a : Fin H) (b : Fin T) (x : Space H T) :
    (gaugeFrame H T).deriv (.inr b) (spaceCxbar a) x = 0 := by
  rw [Frame.deriv_of_hasFDerivAt _ _ (spaceCxbar a).hasFDerivAt]
  simp [gaugeFrame]

theorem gauge_deriv_real (b b' : Fin T) (x : Space H T) :
    (gaugeFrame H T).deriv (.inr b) (spaceCr b') x = if b' = b then 1/4 else 0 := by
  rw [Frame.deriv_of_hasFDerivAt _ _ (spaceCr b').hasFDerivAt]
  simp [gaugeFrame,Pi.single_apply,apply_ite]

/-- The energy, expressed as a polynomial in complex-valued real-linear
coordinates. -/
theorem esq_complex (x : Space H T) :
    (Space.esq x : ℂ) =
      (∑ a, spaceCx a x * spaceCxbar a x) + ∑ b, spaceCr b x * spaceCr b x := by
  simp [Space.esq,Complex.ofReal_add,Complex.ofReal_sum,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,pow_two]

private theorem gauge_deriv_add (i : Fin H ⊕ Fin T) {f g : Space H T → ℂ} {x : Space H T}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    (gaugeFrame H T).deriv i (fun y => f y + g y) x =
      (gaugeFrame H T).deriv i f x + (gaugeFrame H T).deriv i g x := by
  simp only [Frame.deriv, fderiv_fun_add hf hg, add_apply]
  ring

theorem gauge_deriv_energy (i : Fin H ⊕ Fin T) (x : Space H T) :
    (gaugeFrame H T).deriv i (fun y => (Space.esq y : ℂ)) x = -radialLinear x i := by
  simp_rw [esq_complex]
  have hh (a : Fin H) : DifferentiableAt ℝ (fun y : Space H T => spaceCx a y * spaceCxbar a y) x :=
    (spaceCx a).differentiableAt.mul (spaceCxbar a).differentiableAt
  have hr (b : Fin T) : DifferentiableAt ℝ (fun y : Space H T => spaceCr b y * spaceCr b y) x :=
    (spaceCr b).differentiableAt.mul (spaceCr b).differentiableAt
  rw [gauge_deriv_add i (DifferentiableAt.fun_sum fun a _ => hh a)
    (DifferentiableAt.fun_sum fun b _ => hr b),
    Frame.deriv_sum _ _ _ _ (fun a _ => hh a),Frame.deriv_sum _ _ _ _ (fun b _ => hr b)]
  simp_rw [Frame.deriv_mul _ _ (ContinuousLinearMap.differentiableAt _) (ContinuousLinearMap.differentiableAt _)]
  cases i with
  | inl a =>
    simp only [gauge_deriv_hol,gauge_deriv_bar,gauge_deriv_hol_real,radialLinear,
      zero_mul,mul_zero,add_zero,Finset.sum_const_zero,
      ite_mul,one_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,spaceCxbar_apply,neg_neg]
  | inr b =>
    simp only [gauge_deriv_real_hol,gauge_deriv_real_bar,gauge_deriv_real,radialLinear,
      zero_mul,mul_zero,add_zero,Finset.sum_const_zero,zero_add,
      ite_mul,mul_ite,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,spaceCr_apply]
    ring

theorem radialGen_injective : Function.Injective (radialGen (H := H) (T := T)) := by
  intro i j h
  cases i <;> cases j <;> simpa [radialGen,Dir.bar,Dir.real] using h

/-- Summing contraction with the weighted spatial generators extracts
exactly the left time coefficient of the normalized ordered factors. -/
theorem radial_contract_list (c : Fin H ⊕ Fin T → ℂ) (l : List (Fin H ⊕ Fin T)) :
    (∑ i, c i • contract (radialGen i) (l.map (θ ∘ radialGen)).prod) =
      timeCoeff (θ ∘ radialGen) c l := by
  induction l with
  | nil => simp [timeCoeff,contract_one]
  | cons j l ih =>
    simp only [List.map_cons,List.prod_cons,timeCoeff,Function.comp_apply,contract_θ_mul,
      smul_sub,smul_smul,Finset.sum_sub_distrib]
    simp_rw [← mul_smul_comm]
    rw [← Finset.mul_sum,ih]
    congr 1
    simp only [radialGen_injective.eq_iff, mul_ite,mul_one,mul_zero,ite_smul,zero_smul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- The same frame indexed by the full exterior algebra, with zero
time direction. -/
def gaugeFrameFull (H T : ℕ) : Frame (Space H T) (Dir H T) where
  re j := match ofLex j with
    | .inl i => (gaugeFrame H T).re (ofLex i)
    | .inr _ => 0
  im j := match ofLex j with
    | .inl i => (gaugeFrame H T).im (ofLex i)
    | .inr _ => 0

theorem gaugeFull_deriv (i : Fin H ⊕ Fin T) (f : Space H T → ℂ) (x : Space H T) :
    (gaugeFrameFull H T).deriv (radialGen i) f x = (gaugeFrame H T).deriv i f x := by
  cases i <;> rfl

/-- The gauge fixing operator on spatial forms. -/
def gaugeFix (ω : Form (Space H T) (Dir H T)) : Form (Space H T) (Dir H T) :=
  fun x => ∑ i : Fin H ⊕ Fin T, contract (radialGen i)
    (Form.mapCoeff ((gaugeFrameFull H T).deriv (radialGen i)) ω x)

end HTProof
end
