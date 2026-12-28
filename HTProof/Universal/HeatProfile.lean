module

public import HTProof.Universal.GaugeParametrixSlab

/-!
# The profile of the heat kernel and its integral over a time interval

Layer U, for the propagator of section 1 of `SPEC.md`. Smoothness and integrability of the Gaussian
profile, and of its integral over the times between two positive scales.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Filter Topology MeasureTheory Set Grassmann
open scoped Classical

variable {H T : ℕ}

theorem heatRho_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (heatRho (H := H) (T := T) t) := by
  by_contra h
  have hz := integral_undef h
  rw [integral_heatRho ht] at hz
  exact pow_ne_zero H Real.pi_ne_zero hz

end HTProof

namespace HTProof

open Filter Topology MeasureTheory Set Grassmann
open scoped Classical

namespace RadialHeat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → ℝ} {g : E → ℂ} {x : E}

theorem spatial_slab_derivative (r ε L : ℝ) (ha : DifferentiableAt ℝ a x)
    (hg : DifferentiableAt ℝ g x) (hε : 0 < ε) (v : E) :
    fderiv ℝ (fun y => g y * (slab r ε L (a y) : ℂ)) x v =
      fderiv ℝ g x v * (slab r ε L (a x) : ℂ) -
        (g x * (fderiv ℝ a x v : ℂ)) * (slab (r-1) ε L (a x) : ℂ) := by
  have h := (slab_deriv r ε L (a x) hε).hasFDerivAt.comp x ha.hasFDerivAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x h
  change fderiv ℝ (g * (Complex.ofRealCLM ∘ slab r ε L ∘ a)) x v = _
  rw [(hg.hasFDerivAt.mul hc).fderiv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    Complex.ofRealCLM_apply,Function.comp_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

end RadialHeat

variable {H T : ℕ}

def slabMultiplier (I : Finset (Dir H T)) (x : Space H T) : ℂ :=
  ((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ) * Grassmann.coeff I (radialForm x)

theorem slabMultiplier_smooth (I : Finset (Dir H T)) :
    ContDiff ℝ (⊤ : ℕ∞) (slabMultiplier I) :=
  contDiff_const.mul (radialForm_smooth I)

theorem slab_density_eq (I : Finset (Dir H T)) (t : ℝ) (ht : 0 < t) :
    (fun x : Space H T => Form.coeff I propagatorP (x,t)) =
      fun x => slabMultiplier I x *
        (RadialHeat.density (radialPower H T) (Space.esq x) t : ℂ) := by
  funext x
  rw [Form.coeff,propagatorP_radial x ht,RadialHeat.density_pos ht]
  simp only [slabMultiplier,map_smul,smul_eq_mul,Complex.ofReal_mul]
  ring

theorem slab_radial_eq (ε L : ℝ) (hε : 0 < ε) (I : Finset (Dir H T)) :
    Form.coeff I (slabPropagator ε L) =
      fun x => slabMultiplier I x * (RadialHeat.slab (radialPower H T) ε L (Space.esq x) : ℂ) := by
  funext x
  change Grassmann.coeff I (slabPropagator ε L x) = _
  rw [slabPropagator_radial ε L hε x,map_smul,smul_eq_mul,slabMultiplier]
  ring

end HTProof

namespace HTProof.Graph

open MeasureTheory Filter Topology
open scoped Classical
open Grassmann GraphDir

variable {H T : ℕ}

theorem smooth_y (i : Fin H) (v : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Space H T => yCoord i (y,v)) := by
  exact (Complex.conjCLE.contDiff.comp (f := fun y : Space H T => y.1 i)
    (by fun_prop)).div_const (v : ℂ)

end HTProof.Graph

end
