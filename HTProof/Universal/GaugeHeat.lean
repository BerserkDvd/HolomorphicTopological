module

public import HTProof.Universal.GaugeFixing
public import HTProof.Analysis.HeatRadialDerivative

/-!
# The gauge-fixed heat kernel

The Schwinger time coefficient of the actual HT mixed propagator is
the gauge fix of its heat component, at every positive time.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Grassmann Complex
open scoped Classical

variable {H T : ℕ}

def heatTopForm (H T : ℕ) : Grassmann (Dir H T) :=
  ((Dir.spaceList : List (Dir H T)).map θ).prod

def heatScalar (t : ℝ) (x : Space H T) : ℂ :=
  ((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ) *
    (RadialHeat.density (radialPower H T + 1) (Space.esq x) t : ℂ)

theorem heatScalar_smooth (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (heatScalar (H := H) (T := T) t) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space H T =>
      (t ^ (radialPower H T + 1)) * Real.exp (-Space.esq x / t)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (Space.esq_smooth.neg.div_const t))
  have he : heatScalar (H := H) (T := T) t =
      fun x => ((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ) *
        ((t ^ (radialPower H T + 1)) * Real.exp (-Space.esq x / t) : ℝ) := by
    funext x
    rw [heatScalar,RadialHeat.density_pos ht]
  rw [he]
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)

theorem heatK_radial (x : Space H T) {t : ℝ} (ht : 0 < t) :
    propagatorK (x,t) = heatScalar t x • heatTopForm H T := by
  have hp : t ^ (radialPower H T + 1) = t⁻¹ ^ H * (Real.sqrt t)⁻¹ ^ T := by
    rw [Real.rpow_add ht,radialPower_eq H T ht,Real.rpow_one]
    field_simp
  rw [propagatorK_eq,weight_radial x ht,heatScalar,heatTopForm,RadialHeat.density_pos ht,hp]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow]
  congr 1
  ring

theorem heatTop_radialList :
    heatTopForm H T = (((List.finRange H).map Sum.inl ++ (List.finRange T).map Sum.inr).map
      (θ ∘ radialGen)).prod := by
  simp [heatTopForm,Dir.spaceList,List.ofFn_eq_map,List.map_append,List.map_map,Function.comp_def,radialGen]

theorem gauge_heatScalar (x : Space H T) (i : Fin H ⊕ Fin T) {t : ℝ} (ht : 0 < t) :
    (gaugeFrame H T).deriv i (heatScalar t) x =
      (((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ) *
        (RadialHeat.density (radialPower H T) (Space.esq x) t : ℂ)) * radialLinear x i := by
  let C : ℂ := (Real.pi ^ (-(T : ℝ)/2) : ℝ)
  have hcast : fderiv ℝ (fun y : Space H T => (Space.esq y : ℂ)) x =
      Complex.ofRealCLM.comp (fderiv ℝ Space.esq x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      ((Space.esq_smooth.differentiable (by simp) x).hasFDerivAt)).fderiv
  have hE := gauge_deriv_energy i x
  rw [Frame.deriv,hcast] at hE
  simp only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply] at hE
  have h (v : Space H T) :
      fderiv ℝ (heatScalar t) x v =
        -(C * (fderiv ℝ Space.esq x v : ℂ)) *
          (RadialHeat.density (radialPower H T) (Space.esq x) t : ℂ) := by
    unfold heatScalar
    have h := RadialHeat.spatial_density_derivative (radialPower H T+1)
      (Space.esq_smooth.differentiable (by simp) x)
      (g := fun _ : Space H T => C) (differentiableAt_const _) ht v
    simpa [C,add_sub_cancel_right] using h
  rw [Frame.deriv,h,h]
  have he : (fderiv ℝ Space.esq x ((gaugeFrame H T).re i) : ℂ) +
      Complex.I * (fderiv ℝ Space.esq x ((gaugeFrame H T).im i) : ℂ) = -radialLinear x i := hE
  calc
    _ = -(C * ((fderiv ℝ Space.esq x ((gaugeFrame H T).re i) : ℂ) +
      Complex.I * (fderiv ℝ Space.esq x ((gaugeFrame H T).im i) : ℂ))) *
      (RadialHeat.density (radialPower H T) (Space.esq x) t : ℂ) := by ring
    _ = _ := by rw [he]; dsimp [C]; ring

/-- The precise gauge-fixing operator recovers the propagator used
throughout U8. The equality retains the exterior signs. -/
theorem gaugeFix_heat (t : ℝ) (ht : 0 < t) :
    gaugeFix (fun x : Space H T => propagatorK (x,t)) =
      fun x => propagatorP (x,t) := by
  funext x
  have hk : (fun y : Space H T => propagatorK (y,t)) =
      fun y => heatScalar t y • heatTopForm H T :=
    funext fun y => heatK_radial y ht
  rw [gaugeFix,hk]
  simp_rw [Form.mapCoeff_deriv_smul_const _ _ _ ((heatScalar_smooth t ht).differentiable (by simp) x)]
  simp_rw [gaugeFull_deriv,gauge_heatScalar x _ ht,map_smul,mul_smul]
  rw [← Finset.smul_sum,← Finset.smul_sum,heatTop_radialList,radial_contract_list,← radialForm,
    propagatorP_radial x ht,RadialHeat.density_pos ht]
  simp only [smul_smul,Complex.ofReal_mul]


end HTProof
end
