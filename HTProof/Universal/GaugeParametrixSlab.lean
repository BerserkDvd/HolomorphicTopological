module

public import HTProof.Universal.GaugeHeat
public import HTProof.Analysis.RadialHeatSlab

/-!
# Gauge fixing a regulated propagator with compact support

The compact cutoff on the heat primitive has to be differentiated
by the gauge fixing operator. Its contribution is an explicit
commutator on the top exterior form. The identity holds on the
diagonal as well, before removing the positive lower cutoff.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Grassmann Complex MeasureTheory Set
open scoped Classical

variable {H T : ℕ}

def gaugeCutVector (χ : Space H T → ℂ) (x : Space H T) : Grassmann (Dir H T) :=
  ∑ i : Fin H ⊕ Fin T, (gaugeFrame H T).deriv i χ x •
    contract (radialGen i) (heatTopForm H T)

theorem gaugeFix_scalar (f : Space H T → ℂ) {x : Space H T}
    (hf : DifferentiableAt ℝ f x) :
    gaugeFix (fun y => f y • heatTopForm H T) x = gaugeCutVector f x := by
  simp only [gaugeFix,gaugeCutVector,Form.mapCoeff_deriv_smul_const _ _ _ hf,
    gaugeFull_deriv,map_smul]

theorem gaugeFix_cutoff_scalar (χ f : Space H T → ℂ) {x : Space H T}
    (hc : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) :
    gaugeFix (fun y => (χ y * f y) • heatTopForm H T) x =
      χ x • gaugeFix (fun y => f y • heatTopForm H T) x +
        f x • gaugeCutVector χ x := by
  have hcf : DifferentiableAt ℝ (fun y => χ y * f y) x := hc.mul hf
  rw [gaugeFix_scalar _ hcf,gaugeFix_scalar _ hf]
  simp only [gaugeCutVector,Frame.deriv_mul _ _ hc hf,add_smul,mul_smul,
    Finset.sum_add_distrib,Finset.smul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm]

/-- A radial primitive whose radius derivative is `-j'` has gauge
derivative equal to `j'` times the signed radial linear function. -/
theorem gauge_radius_scalar (j : ℝ → ℝ) (j' : ℝ) (C : ℂ)
    (x : Space H T) (i : Fin H ⊕ Fin T)
    (hj : HasDerivAt j (-j') (Space.esq x)) :
    (gaugeFrame H T).deriv i (fun y => C * (j (Space.esq y) : ℂ)) x =
      (C * (j' : ℂ)) * radialLinear x i := by
  have ha := (Space.esq_smooth.differentiable (by simp) x).hasFDerivAt
  have hcast : fderiv ℝ (fun y : Space H T => (Space.esq y : ℂ)) x =
      Complex.ofRealCLM.comp (fderiv ℝ Space.esq x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x ha).fderiv
  have hE := gauge_deriv_energy i x
  rw [Frame.deriv,hcast] at hE
  simp only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply] at hE
  have h := (hj.hasFDerivAt.comp x ha)
  have hc := (Complex.ofRealCLM.hasFDerivAt.comp x h).const_mul C
  change (gaugeFrame H T).deriv i (fun y => C * (Complex.ofRealCLM ∘ j ∘ Space.esq) y) x = _
  rw [Frame.deriv_of_hasFDerivAt _ _ hc]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,Complex.ofRealCLM_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_neg]
  calc
    _ = -(C * (j' : ℂ)) * ((fderiv ℝ Space.esq x ((gaugeFrame H T).re i) : ℂ) +
      Complex.I * (fderiv ℝ Space.esq x ((gaugeFrame H T).im i) : ℂ)) := by ring
    _ = _ := by rw [hE]; ring

theorem gaugeFix_radius (j : ℝ → ℝ) (j' : ℝ) (C : ℂ)
    (x : Space H T) (hj : HasDerivAt j (-j') (Space.esq x)) :
    gaugeFix (fun y => (C * (j (Space.esq y) : ℂ)) • heatTopForm H T) x =
      (C * (j' : ℂ)) • radialForm x := by
  have hf : DifferentiableAt ℝ (fun y : Space H T => C * (j (Space.esq y) : ℂ)) x :=
    ((Complex.ofRealCLM.hasFDerivAt.comp x (hj.hasFDerivAt.comp x
      (Space.esq_smooth.differentiable (by simp) x).hasFDerivAt)).const_mul C).differentiableAt
  rw [gaugeFix_scalar _ hf,gaugeCutVector]
  simp_rw [gauge_radius_scalar j j' C x _ hj,mul_smul]
  rw [← Finset.smul_sum,← Finset.smul_sum,heatTop_radialList,radial_contract_list,← radialForm,smul_smul]

def slabHeatScalar (ε L : ℝ) (x : Space H T) : ℂ :=
  ((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ) *
    (RadialHeat.slab (radialPower H T + 1) ε L (Space.esq x) : ℂ)

def slabPropagator (ε L : ℝ) : Form (Space H T) (Dir H T) :=
  Form.ofCoeff fun I x => ∫ t in Icc ε L, Form.coeff I propagatorP (x,t)

def slabParametrix (χ : Space H T → ℂ) (ε L : ℝ) : Form (Space H T) (Dir H T) :=
  fun x => (χ x * slabHeatScalar ε L x) • heatTopForm H T

theorem slabParametrix_coeff (χ : Space H T → ℂ) (ε L : ℝ) (hε : 0 < ε)
    (I : Finset (Dir H T)) (x : Space H T) :
    Form.coeff I (slabParametrix χ ε L) x =
      ∫ t in Icc ε L, χ x * Form.coeff I propagatorK (x,t) := by
  have he (t : ℝ) (ht : t ∈ Icc ε L) :
      χ x * Form.coeff I propagatorK (x,t) =
        (χ x * ((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ) * Grassmann.coeff I (heatTopForm H T)) *
          (RadialHeat.density (radialPower H T+1) (Space.esq x) t : ℂ) := by
    rw [Form.coeff,heatK_radial x (hε.trans_le ht.1),heatScalar,map_smul,smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc he,integral_const_mul,integral_complex_ofReal,
    Form.coeff,slabParametrix,map_smul,smul_eq_mul,slabHeatScalar,RadialHeat.slab]
  ring

theorem slabPropagator_radial (ε L : ℝ) (hε : 0 < ε) (x : Space H T) :
    slabPropagator ε L x =
      (((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ) *
        (RadialHeat.slab (radialPower H T) ε L (Space.esq x) : ℂ)) • radialForm x := by
  refine Grassmann.monomial.ext_elem fun I => ?_
  change Form.coeff I (slabPropagator ε L) x = Grassmann.coeff I
    ((((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ) *
      (RadialHeat.slab (radialPower H T) ε L (Space.esq x) : ℂ)) • radialForm x)
  rw [slabPropagator,Form.coeff_ofCoeff]
  have he (t : ℝ) (ht : t ∈ Icc ε L) : Form.coeff I propagatorP (x,t) =
      (((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ) * Grassmann.coeff I (radialForm x)) *
        (RadialHeat.density (radialPower H T) (Space.esq x) t : ℂ) := by
    rw [Form.coeff,propagatorP_radial x (hε.trans_le ht.1),RadialHeat.density_pos (hε.trans_le ht.1)]
    simp only [map_smul,smul_eq_mul,Complex.ofReal_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc he,integral_const_mul,integral_complex_ofReal,
    RadialHeat.slab,map_smul,smul_eq_mul]
  ring

/-- Exact finite-cutoff formula for the CG propagator, including the
cutoff commutator. The term multiplying the derivative of the cutoff
is the heat primitive (not the propagator primitive). -/
theorem gaugeFix_slabParametrix (χ : Space H T → ℂ) (ε L : ℝ) (hε : 0 < ε)
    (x : Space H T) (hc : DifferentiableAt ℝ χ x) :
    gaugeFix (slabParametrix χ ε L) x =
      χ x • slabPropagator ε L x + slabHeatScalar ε L x • gaugeCutVector χ x := by
  have hd := RadialHeat.slab_deriv (radialPower H T+1) ε L (Space.esq x) hε
  have hf : DifferentiableAt ℝ (slabHeatScalar (H := H) (T := T) ε L) x :=
    ((Complex.ofRealCLM.hasFDerivAt.comp x (hd.hasFDerivAt.comp x
      (Space.esq_smooth.differentiable (by simp) x).hasFDerivAt)).const_mul _).differentiableAt
  unfold slabParametrix
  rw [gaugeFix_cutoff_scalar _ _ hc hf,slabPropagator_radial ε L hε x]
  have he := gaugeFix_radius (RadialHeat.slab (radialPower H T+1) ε L)
    (RadialHeat.slab (radialPower H T) ε L (Space.esq x))
    (((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ)) x (by simpa only [add_sub_cancel_right] using hd)
  exact congrArg (fun v => χ x • v + slabHeatScalar ε L x • gaugeCutVector χ x) he


end HTProof
end
