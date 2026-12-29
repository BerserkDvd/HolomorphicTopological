module

public import HTProof.Universal.GaugeParametrixSlab

/-!
# The propagator as a function of the distance

Layer U, for statement D8 of `SPEC.md`, section 7. Every coefficient of the propagators `p_t` and
`P_ε^L` of section 1 is a function of `|x|²` times a smooth function `slabMultiplier`, which does
not depend on the time (`slab_density_eq`, `slab_radial_eq`). For `P_ε^L` the function of `|x|²` is
the integral `RadialHeat.slab` over the times between `ε` and `L`, and
`RadialHeat.spatial_slab_derivative` gives its derivatives. The density of the heat kernel is
integrable (`heatRho_integrable`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Filter Topology MeasureTheory Set Grassmann
open scoped Classical

variable {H T : ℕ}

/-- The density of the heat kernel at a positive time is integrable. -/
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

/-- The derivative of a function `g` times the integral `slab` at `a(y)`. In the term with the
derivative of `a` the exponent of the time is lowered by one. -/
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

/-- The factor of the coefficient `I` of the propagator which does not depend on the time: the
coefficient of the form `radialForm` times `π^(-T/2)`. -/
def slabMultiplier (I : Finset (Dir H T)) (x : Space H T) : ℂ :=
  ((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ) * Grassmann.coeff I (radialForm x)

/-- The function `slabMultiplier` is smooth. -/
theorem slabMultiplier_smooth (I : Finset (Dir H T)) :
    ContDiff ℝ (⊤ : ℕ∞) (slabMultiplier I) :=
  contDiff_const.mul (radialForm_smooth I)

/-- The coefficients of `p_t` are the functions `slabMultiplier` times a function of `|x|²` and
`t`. -/
theorem slab_density_eq (I : Finset (Dir H T)) (t : ℝ) (ht : 0 < t) :
    (fun x : Space H T => Form.coeff I propagatorP (x,t)) =
      fun x => slabMultiplier I x *
        (RadialHeat.density (radialPower H T) (Space.esq x) t : ℂ) := by
  funext x
  rw [Form.coeff,propagatorP_radial x ht,RadialHeat.density_pos ht]
  simp only [slabMultiplier,map_smul,smul_eq_mul,Complex.ofReal_mul]
  ring

/-- The coefficients of `P_ε^L` are the functions `slabMultiplier` times a function of `|x|²`. -/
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

/-- The coordinate `x̄_i / v` is a smooth function of the position. -/
theorem smooth_y (i : Fin H) (v : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Space H T => yCoord i (y,v)) := by
  exact (Complex.conjCLE.contDiff.comp (f := fun y : Space H T => y.1 i)
    (by fun_prop)).div_const (v : ℂ)

end HTProof.Graph

end
