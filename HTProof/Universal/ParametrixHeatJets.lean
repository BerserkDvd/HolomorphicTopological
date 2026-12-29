module

public import HTProof.Universal.ParametrixEdgeHeat
public import HTProof.Universal.HeatProfile

/-!
# Holomorphic derivatives of the propagator

Layer U, for statement D8 of `SPEC.md`, section 7. Let `p_t` be the coefficient of `dt` in the mixed
propagator. Its holomorphic derivative `∂/∂x_a` is its product with `-x̄_a/t`, because the other
factors depend only on `x̄`, on the topological coordinates and on `t`. So the derivatives along a
word are the product with `heatWordFactor` (`holWord_heat`). This is the factor which the
derivatives in the formal shift give on an edge of a graph (`Graph.jetPull_heat`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Grassmann Complex
open scoped Classical

variable {H T : ℕ}

/-- The holomorphic derivatives of the functions `radialLinear` are zero. -/
theorem holDir_radialLinear (a : Fin H) (i : Fin H ⊕ Fin T) (x : Space H T) :
    holDir a (fun y => radialLinear y i) x = 0 := by
  cases i with
  | inl b =>
    have he : (fun y : Space H T => radialLinear y (.inl b : Fin H ⊕ Fin T)) =
        fun y => (0 : ℂ) - spaceCxbar b y := by
      funext y; simp [radialLinear,spaceCxbar_apply]
    rw [he,holDir,Frame.deriv_sub _ _ (differentiableAt_const _) (spaceCxbar b).differentiableAt,
      Frame.deriv_const,gauge_deriv_bar,sub_zero]
  | inr b =>
    have he : (fun y : Space H T => radialLinear y (.inr b : Fin H ⊕ Fin T)) =
        fun y => spaceCr b y * (-(1/2) : ℂ) := by
      funext y; simp only [radialLinear,spaceCr_apply]; ring
    rw [he,holDir,Frame.deriv_mul_const _ _ (spaceCr b).differentiableAt,gauge_deriv_hol_real,zero_mul]

/-- The holomorphic derivatives of the form `radialForm` are zero. -/
theorem holDir_radialForm (a : Fin H) (I : Finset (Dir H T)) (x : Space H T) :
    holDir a (fun y => Grassmann.coeff I (radialForm y)) x = 0 := by
  have he : (fun y : Space H T => Grassmann.coeff I (radialForm y)) =
      fun y => ∑ i : Fin H ⊕ Fin T, radialLinear y i *
        Grassmann.coeff I (contract (radialGen i) (heatTopForm H T)) := by
    funext y
    rw [radialForm,← radial_contract_list,← heatTop_radialList]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [he,holDir,Frame.deriv_sum _ _ _ _ (fun i _ => ((radialLinear_smooth i).differentiable (by simp) x).mul_const _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Frame.deriv_mul_const _ _ ((radialLinear_smooth i).differentiable (by simp) x)]
  change holDir a (fun y => radialLinear y i) x * _ = 0
  rw [holDir_radialLinear,zero_mul]

/-- The holomorphic derivatives of the functions `slabMultiplier` are zero. -/
theorem holDir_multiplier (a : Fin H) (I : Finset (Dir H T)) (x : Space H T) :
    holDir a (slabMultiplier I) x = 0 := by
  have he : slabMultiplier I = fun y : Space H T =>
    Grassmann.coeff I (radialForm y) * (((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ)) := by
    funext y; simp only [slabMultiplier,mul_comm]
  rw [he,holDir,Frame.deriv_mul_const _ _ ((radialForm_smooth I).differentiable (by simp) x)]
  change holDir a (fun y => Grassmann.coeff I (radialForm y)) x * _ = 0
  rw [holDir_radialForm,zero_mul]

/-- The holomorphic derivative `∂/∂x_a` of the function `t^r e^(-|x|²/t)` is its product with
`-x̄_a/t`. -/
theorem holDir_density (a : Fin H) (r : ℝ) (x : Space H T) {t : ℝ} (ht : 0 < t) :
    holDir a (fun y => (RadialHeat.density r (Space.esq y) t : ℂ)) x =
      -yCoord a (x,t) * (RadialHeat.density r (Space.esq x) t : ℂ) := by
  have h (v : Space H T) :
      fderiv ℝ (fun y : Space H T => (RadialHeat.density r (Space.esq y) t : ℂ)) x v =
        -(fderiv ℝ Space.esq x v : ℂ) * (RadialHeat.density (r-1) (Space.esq x) t : ℂ) := by
    simpa using RadialHeat.spatial_density_derivative r
      (Space.esq_smooth.differentiable (by simp) x)
      (g := fun _ : Space H T => (1 : ℂ)) (differentiableAt_const _) ht v
  have hcast : fderiv ℝ (fun y : Space H T => (Space.esq y : ℂ)) x =
      Complex.ofRealCLM.comp (fderiv ℝ Space.esq x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      ((Space.esq_smooth.differentiable (by simp) x).hasFDerivAt)).fderiv
  have he := gauge_deriv_energy (.inl a) x
  rw [Frame.deriv,hcast] at he
  simp only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,radialLinear,neg_neg] at he
  rw [holDir,Frame.deriv,h,h]
  calc
    _ = -((fderiv ℝ Space.esq x ((gaugeFrame H T).re (.inl a)) : ℂ) +
      Complex.I * (fderiv ℝ Space.esq x ((gaugeFrame H T).im (.inl a)) : ℂ)) *
      (RadialHeat.density (r-1) (Space.esq x) t : ℂ) := by ring
    _ = _ := by
      rw [he,RadialHeat.density_pos ht,RadialHeat.density_pos ht,Real.rpow_sub ht,Real.rpow_one,
        yCoord]
      push_cast
      ring

/-- The function `t^r e^(-|x|²/t)` is smooth in the position, for `t > 0`. -/
theorem heatDensity_smooth (r t : ℝ) (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Space H T =>
      (RadialHeat.density r (Space.esq y) t : ℂ)) := by
  have he : (fun y : Space H T => (RadialHeat.density r (Space.esq y) t : ℂ)) =
      Complex.ofRealCLM ∘ (fun y => t ^ r * Real.exp (-Space.esq y / t)) := by
    funext y
    rw [RadialHeat.density_pos ht]; rfl
  rw [he]
  exact Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_exp.comp (Space.esq_smooth.neg.div_const t)))

/-- The coefficients of `p_t` are smooth functions of the position. -/
theorem heatCoeff_smooth (I : Finset (Dir H T)) (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Space H T => Form.coeff I propagatorP (y,t)) := by
  rw [slab_density_eq I t ht]
  exact (slabMultiplier_smooth I).mul (heatDensity_smooth _ t ht)

/-- The holomorphic derivative `∂/∂x_a` of the coefficients of `p_t` is the product with
`-x̄_a/t`. -/
theorem holDir_heat_coeff (a : Fin H) (I : Finset (Dir H T)) (x : Space H T)
    {t : ℝ} (ht : 0 < t) :
    holDir a (fun y => Form.coeff I propagatorP (y,t)) x =
      -yCoord a (x,t) * Form.coeff I propagatorP (x,t) := by
  rw [slab_density_eq I t ht,holDir,Frame.deriv_mul _ _
    ((slabMultiplier_smooth I).differentiable (by simp) x)]
  · change holDir a (slabMultiplier I) x * _ + _ * holDir a (fun y =>
      (RadialHeat.density (radialPower H T) (Space.esq y) t : ℂ)) x = _
    rw [holDir_multiplier,holDir_density a _ x ht,zero_mul,zero_add]
    rw [congrFun (slab_density_eq I t ht) x]
    ring
  · exact (heatDensity_smooth _ t ht).differentiable (by simp) x

/-- The product of the functions `-x̄_a/t` over the letters `a` of the word `q`. -/
def heatWordFactor (q : List (Fin H)) (t : ℝ) (x : Space H T) : ℂ :=
  (q.map fun a => -yCoord a (x,t)).prod

/-- The function `heatWordFactor` is smooth in the position. -/
theorem heatWordFactor_smooth (q : List (Fin H)) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (heatWordFactor (T := T) q t) := by
  induction q with
  | nil => exact contDiff_const
  | cons a q ih =>
    exact ((Graph.smooth_y a t).neg).mul ih

theorem holDir_yCoord (a b : Fin H) (t : ℝ) (x : Space H T) :
    holDir a (fun y => -yCoord b (y,t)) x = 0 := by
  have he : (fun y : Space H T => -yCoord b (y,t)) = fun y => spaceCxbar b y * (-(t : ℂ)⁻¹) := by
    funext y; simp [yCoord,div_eq_mul_inv]
  rw [he,holDir,Frame.deriv_mul_const _ _ (spaceCxbar b).differentiableAt,gauge_deriv_bar,zero_mul]

/-- The holomorphic derivatives of the function `heatWordFactor` are zero. -/
theorem holDir_heatWordFactor (a : Fin H) (q : List (Fin H)) (t : ℝ) (x : Space H T) :
    holDir a (heatWordFactor q t) x = 0 := by
  induction q with
  | nil => exact Frame.deriv_const _ _ _ _
  | cons b q ih =>
    change (gaugeFrame H T).deriv (.inl a) (fun y => -yCoord b (y,t) * heatWordFactor q t y) x = 0
    rw [Frame.deriv_mul _ _ ((Graph.smooth_y b t).neg.differentiable (by simp) x)
      ((heatWordFactor_smooth q t).differentiable (by simp) x)]
    change holDir a (fun y => -yCoord b (y,t)) x * _ + _ * holDir a (heatWordFactor q t) x = 0
    rw [holDir_yCoord,ih,zero_mul,mul_zero,add_zero]

/-- **The holomorphic derivatives of `p_t` along the word `q`** are its product with
`heatWordFactor`. -/
theorem holWord_heat (q : List (Fin H)) (I : Finset (Dir H T))
    {t : ℝ} (ht : 0 < t) :
    holWord q (fun y : Space H T => Form.coeff I propagatorP (y,t)) =
      fun y => heatWordFactor q t y * Form.coeff I propagatorP (y,t) := by
  induction q with
  | nil => funext y; simp [holWord,heatWordFactor]
  | cons a q ih =>
    change holDir a (holWord q (fun y => Form.coeff I propagatorP (y,t))) = _
    rw [ih]; funext x
    unfold holDir
    rw [Frame.deriv_mul _ _ ((heatWordFactor_smooth q t).differentiable (by simp) x)
      ((heatCoeff_smooth I t ht).differentiable (by simp) x)]
    change holDir a (heatWordFactor q t) x * _ + _ *
      holDir a (fun y => Form.coeff I propagatorP (y,t)) x = _
    rw [holDir_heatWordFactor,holDir_heat_coeff a I x ht,zero_mul,zero_add]
    simp only [heatWordFactor,List.map_cons,List.prod_cons]
    ring


namespace Graph

variable {n m : ℕ} (G : Graph n m)

/-- **The pullback along an edge of the derivatives of `p_t`** along a word is `longKernel` times
`heatWordFactor`. -/
theorem jetPull_heat (e : Fin m) (q : List (Fin H)) (t : ℝ) (ht : 0 < t)
    (x : Space H T) :
    G.jetPull e q (fun y => propagatorP (y,t)) x =
      heatWordFactor q t x • G.longKernel e t x := by
  have he : holJetForm q (fun y => propagatorP (y,t)) x =
      heatWordFactor q t x • propagatorP (x,t) := by
    refine Grassmann.monomial.ext_elem fun I => ?_
    change Form.coeff I (holJetForm q (fun y => propagatorP (y,t))) x = Grassmann.coeff I (heatWordFactor q t x • propagatorP (x,t))
    rw [holJetForm_coeff,map_smul,smul_eq_mul]
    exact congrFun (holWord_heat q I ht) x
  rw [jetPull,he,map_smul,G.parametrixPull_heat e t ht x]

end Graph

end HTProof
end
