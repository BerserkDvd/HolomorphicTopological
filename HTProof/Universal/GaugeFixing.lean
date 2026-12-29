module

public import HTProof.Universal.PropagatorRadial

/-!
# The gauge fixing operator

Layer U, for statement D8 of `SPEC.md`, section 7. The gauge fixing operator of section 1 is the sum
over the holomorphic directions of `∂/∂x_a ι_a` plus `1/4` times the sum over the topological
directions of `∂/∂x_b ι_b`. Here `ι` removes the differential `dx̄_a` or `dx_b` from the left
(`gaugeFix`).

* `gauge_deriv_energy`: the derivatives of `|x|²` in these directions are minus the functions
  `radialLinear`.
* `radial_contract_list`: the sum of the contractions `ι` with given weights maps an ordered product
  of differentials to its coefficient `timeCoeff` for these weights.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Complex Grassmann
open scoped Classical

variable {H T : ℕ}

/-- The derivatives `∂/∂x_a` for the holomorphic and `1/4 ∂/∂x_b` for the topological directions.
The factor `1/4` is the one of `SPEC.md`, section 1. -/
def gaugeFrame (H T : ℕ) : Frame (Space H T) (Fin H ⊕ Fin T) where
  re
    | .inl a => (Pi.single a (1/2 : ℂ),0)
    | .inr b => (0,Pi.single b (1/4 : ℝ))
  im
    | .inl a => (Pi.single a (-Complex.I/2),0)
    | .inr _ => 0

/-- The holomorphic coordinate `x_a` of the space of positions, as a continuous real-linear
function. -/
def spaceCx (a : Fin H) : Space H T →L[ℝ] ℂ :=
  (cx a).comp (ContinuousLinearMap.inl ℝ (Space H T) ℝ)

/-- The coordinate `x̄_a` of the space of positions. -/
def spaceCxbar (a : Fin H) : Space H T →L[ℝ] ℂ :=
  (cxbar a).comp (ContinuousLinearMap.inl ℝ (Space H T) ℝ)

/-- The topological coordinate `x_b` of the space of positions, with complex values. -/
def spaceCr (b : Fin T) : Space H T →L[ℝ] ℂ :=
  (cr b).comp (ContinuousLinearMap.inl ℝ (Space H T) ℝ)

/-- The value of the coordinate `x_a` at the position `x`. -/
@[simp] theorem spaceCx_apply (a : Fin H) (x : Space H T) : spaceCx a x = x.1 a := rfl
/-- The value of the coordinate `x̄_a` at the position `x`. -/
@[simp] theorem spaceCxbar_apply (a : Fin H) (x : Space H T) :
    spaceCxbar a x = starRingEnd ℂ (x.1 a) := rfl
/-- The value of the coordinate `x_b` at the position `x`. -/
@[simp] theorem spaceCr_apply (b : Fin T) (x : Space H T) : spaceCr b x = x.2 b := rfl

/-- The derivative `∂/∂x_a` of the holomorphic coordinate `x_c` is one for `a = c`, and zero if
not. -/
theorem gauge_deriv_hol (a a' : Fin H) (x : Space H T) :
    (gaugeFrame H T).deriv (.inl a) (spaceCx a') x = if a' = a then 1 else 0 := by
  rw [Frame.deriv_of_hasFDerivAt _ _ (spaceCx a').hasFDerivAt]
  simp only [gaugeFrame,spaceCx_apply,Pi.single_apply]
  split_ifs with h
  · linear_combination (-(1/2 : ℂ)) * Complex.I_sq
  · simp

/-- The holomorphic derivatives of the coordinates `x̄` are zero. -/
theorem gauge_deriv_bar (a a' : Fin H) (x : Space H T) :
    (gaugeFrame H T).deriv (.inl a) (spaceCxbar a') x = 0 := by
  rw [Frame.deriv_of_hasFDerivAt _ _ (spaceCxbar a').hasFDerivAt]
  simp only [gaugeFrame,spaceCxbar_apply,Pi.single_apply]
  split_ifs with h
  · simp only [map_div₀,map_one,map_ofNat,map_neg,Complex.conj_I,neg_neg]
    linear_combination (1/2 : ℂ) * Complex.I_sq
  · simp

/-- The holomorphic derivatives of the topological coordinates are zero. -/
theorem gauge_deriv_hol_real (a : Fin H) (b : Fin T) (x : Space H T) :
    (gaugeFrame H T).deriv (.inl a) (spaceCr b) x = 0 := by
  rw [Frame.deriv_of_hasFDerivAt _ _ (spaceCr b).hasFDerivAt]
  simp [gaugeFrame]

/-- The topological derivatives of the holomorphic coordinates are zero. -/
theorem gauge_deriv_real_hol (a : Fin H) (b : Fin T) (x : Space H T) :
    (gaugeFrame H T).deriv (.inr b) (spaceCx a) x = 0 := by
  rw [Frame.deriv_of_hasFDerivAt _ _ (spaceCx a).hasFDerivAt]
  simp [gaugeFrame]

/-- The topological derivatives of the coordinates `x̄` are zero. -/
theorem gauge_deriv_real_bar (a : Fin H) (b : Fin T) (x : Space H T) :
    (gaugeFrame H T).deriv (.inr b) (spaceCxbar a) x = 0 := by
  rw [Frame.deriv_of_hasFDerivAt _ _ (spaceCxbar a).hasFDerivAt]
  simp [gaugeFrame]

/-- The derivative `1/4 ∂/∂x_b` of the topological coordinate `x_c` is `1/4` for `b = c`, and zero
if not. -/
theorem gauge_deriv_real (b b' : Fin T) (x : Space H T) :
    (gaugeFrame H T).deriv (.inr b) (spaceCr b') x = if b' = b then 1/4 else 0 := by
  rw [Frame.deriv_of_hasFDerivAt _ _ (spaceCr b').hasFDerivAt]
  simp [gaugeFrame,Pi.single_apply,apply_ite]

/-- The function `|x|²` is `∑_a x_a x̄_a + ∑_b x_b²`. -/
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

/-- The derivatives of `|x|²` are `x̄_a` in the holomorphic and `x_b / 2` in the topological
directions. These are minus the functions `radialLinear`. -/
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

/-- Different directions have different differentials `radialGen`. -/
theorem radialGen_injective : Function.Injective (radialGen (H := H) (T := T)) := by
  intro i j h
  cases i <;> cases j <;> simpa [radialGen,Dir.bar,Dir.real] using h

/-- The sum of the contractions with the generators `radialGen i`, with the weights `c i`, maps the
ordered product of the generators of a list to the element `timeCoeff`. -/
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

/-- The derivatives of `gaugeFrame`, indexed by all the differentials `dx̄_a`, `dx_b` and `dt`. The
derivative for `dt` is zero. -/
def gaugeFrameFull (H T : ℕ) : Frame (Space H T) (Dir H T) where
  re j := match ofLex j with
    | .inl i => (gaugeFrame H T).re (ofLex i)
    | .inr _ => 0
  im j := match ofLex j with
    | .inl i => (gaugeFrame H T).im (ofLex i)
    | .inr _ => 0

/-- For a differential of the space the derivative of `gaugeFrameFull` is that of `gaugeFrame`. -/
theorem gaugeFull_deriv (i : Fin H ⊕ Fin T) (f : Space H T → ℂ) (x : Space H T) :
    (gaugeFrameFull H T).deriv (radialGen i) f x = (gaugeFrame H T).deriv i f x := by
  cases i <;> rfl

/-- **The gauge fixing operator** on forms on the space of positions: the sum over the directions of
the derivative of the coefficients, followed by the contraction with the differential. -/
def gaugeFix (ω : Form (Space H T) (Dir H T)) : Form (Space H T) (Dir H T) :=
  fun x => ∑ i : Fin H ⊕ Fin T, contract (radialGen i)
    (Form.mapCoeff ((gaugeFrameFull H T).deriv (radialGen i)) ω x)

end HTProof
end
