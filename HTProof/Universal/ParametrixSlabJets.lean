module

public import HTProof.Universal.ParametrixHeatJets

/-!
# Derivatives of the propagator under the integral over the time

Layer U, for statement D8 of `SPEC.md`, section 7. For `0 < ε` the propagator `P_ε^L` is the
integral of `p_t` over the times `ε ≤ t ≤ L`. Its holomorphic derivatives along a word are the
integrals of those of `p_t` (`holWord_slab_integral`). The pullback of the derivatives along an edge
is the integral of `Graph.longKernel` with the factor `heatWordFactor` (`Graph.jetPull_slab_coeff`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Grassmann Filter Topology Set MeasureTheory
open scoped Classical

variable {H T : ℕ}

/-- The product of the functions `-x̄_a` over the letters `a` of the word `q`. -/
def wordNumerator (q : List (Fin H)) (x : Space H T) : ℂ :=
  (q.map fun a => -spaceCxbar a x).prod

/-- The function `wordNumerator` is smooth. -/
theorem wordNumerator_smooth (q : List (Fin H)) :
    ContDiff ℝ (⊤ : ℕ∞) (wordNumerator (T := T) q) := by
  induction q with
  | nil => exact contDiff_const
  | cons a q ih => exact (spaceCxbar a).contDiff.neg.mul ih

/-- The holomorphic derivatives of the function `wordNumerator` are zero. -/
theorem holDir_wordNumerator (a : Fin H) (q : List (Fin H)) (x : Space H T) :
    holDir a (wordNumerator q) x = 0 := by
  have he : wordNumerator q = heatWordFactor (T := T) q 1 := by
    funext y; simp [wordNumerator,heatWordFactor,yCoord,spaceCxbar_apply]
  rw [he,holDir_heatWordFactor]

/-- The holomorphic derivative of a function `g` times the integral `RadialHeat.slab` at `|y|²`. -/
theorem holDir_radialSlab (a : Fin H) (r ε L : ℝ) (g : Space H T → ℂ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : Space H T) (hε : 0 < ε) :
    holDir a (fun y => g y * (RadialHeat.slab r ε L (Space.esq y) : ℂ)) x =
      holDir a g x * (RadialHeat.slab r ε L (Space.esq x) : ℂ) -
      g x * spaceCxbar a x * (RadialHeat.slab (r-1) ε L (Space.esq x) : ℂ) := by
  have hcast : fderiv ℝ (fun y : Space H T => (Space.esq y : ℂ)) x =
      Complex.ofRealCLM.comp (fderiv ℝ Space.esq x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      ((Space.esq_smooth.differentiable (by simp) x).hasFDerivAt)).fderiv
  have he := gauge_deriv_energy (.inl a) x
  rw [Frame.deriv,hcast] at he
  simp only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,radialLinear,neg_neg] at he
  rw [holDir,Frame.deriv,RadialHeat.spatial_slab_derivative r ε L
    (Space.esq_smooth.differentiable (by simp) x) (hg.differentiable (by simp) x) hε,
    RadialHeat.spatial_slab_derivative r ε L
    (Space.esq_smooth.differentiable (by simp) x) (hg.differentiable (by simp) x) hε]
  unfold holDir Frame.deriv
  rw [spaceCxbar_apply,← he]
  ring

/-- The holomorphic derivatives of `P_ε^L` along a word: every letter `a` gives a factor `-x̄_a` and
lowers the exponent of the time by one. -/
theorem holWord_slab_radial (q : List (Fin H)) (ε L : ℝ) (hε : 0 < ε)
    (I : Finset (Dir H T)) :
    holWord q (Form.coeff I (slabPropagator ε L)) =
      fun x => (wordNumerator q x * slabMultiplier I x) *
        (RadialHeat.slab (radialPower H T - q.length) ε L (Space.esq x) : ℂ) := by
  induction q with
  | nil =>
    rw [show holWord [] (Form.coeff I (slabPropagator ε L)) =
      Form.coeff I (slabPropagator ε L) from rfl,slab_radial_eq ε L hε I]
    funext x; simp [wordNumerator]
  | cons a q ih =>
    change holDir a (holWord q (Form.coeff I (slabPropagator ε L))) = _
    rw [ih]
    funext x
    rw [holDir_radialSlab a _ ε L _ ((wordNumerator_smooth q).mul (slabMultiplier_smooth I)) x hε]
    have hz : holDir a (fun y => wordNumerator q y * slabMultiplier I y) x = 0 := by
      rw [holDir,Frame.deriv_mul _ _ ((wordNumerator_smooth q).differentiable (by simp) x)
        ((slabMultiplier_smooth I).differentiable (by simp) x)]
      change holDir a (wordNumerator q) x * _ + _ * holDir a (slabMultiplier I) x = 0
      rw [holDir_wordNumerator,holDir_multiplier,zero_mul,mul_zero,add_zero]
    rw [hz,zero_mul,zero_sub]
    simp only [wordNumerator,List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [sub_sub]
    ring

/-- The function `heatWordFactor` is `wordNumerator` times a power of `1/t`. -/
theorem heatWordFactor_numerator (q : List (Fin H)) (t : ℝ) (x : Space H T) :
    heatWordFactor q t x = wordNumerator q x * ((t : ℂ)⁻¹)^q.length := by
  induction q with
  | nil => simp [wordNumerator,heatWordFactor]
  | cons a q ih =>
    simp only [heatWordFactor,List.map_cons,List.prod_cons] at ih ⊢
    rw [show (q.map fun a => -yCoord a (x,t)).prod = _ from ih]
    simp only [wordNumerator,List.map_cons,List.prod_cons,List.length_cons,pow_succ,yCoord,
      spaceCxbar_apply,div_eq_mul_inv]
    ring

/-- At a positive time the holomorphic derivatives along the word `q` of the coefficient `I` of
`p_t` are the product of `wordNumerator`, `slabMultiplier` and a function of `|x|²` and `t`. -/
theorem holWord_heat_radial (q : List (Fin H)) (I : Finset (Dir H T))
    (x : Space H T) {t : ℝ} (ht : 0 < t) :
    holWord q (fun y => Form.coeff I propagatorP (y,t)) x =
      (wordNumerator q x * slabMultiplier I x) *
        (RadialHeat.density (radialPower H T - q.length) (Space.esq x) t : ℂ) := by
  rw [congrFun (holWord_heat q I ht) x,heatWordFactor_numerator,
    congrFun (slab_density_eq I t ht) x,RadialHeat.density_pos ht,RadialHeat.density_pos ht,
    Real.rpow_sub ht,Real.rpow_natCast]
  push_cast
  simp only [div_eq_mul_inv,inv_pow]
  ring

/-- **The holomorphic derivatives of `P_ε^L`** along a word are the integrals over the time of those
of `p_t`. -/
theorem holWord_slab_integral (q : List (Fin H)) (ε L : ℝ) (hε : 0 < ε)
    (I : Finset (Dir H T)) (x : Space H T) :
    holWord q (Form.coeff I (slabPropagator ε L)) x =
      ∫ t in Icc ε L, holWord q (fun y => Form.coeff I propagatorP (y,t)) x := by
  rw [holWord_slab_radial q ε L hε I]
  rw [setIntegral_congr_fun measurableSet_Icc
    (fun t ht => holWord_heat_radial q I x (hε.trans_le ht.1)),
    integral_const_mul,integral_complex_ofReal]
  rfl

/-- The holomorphic derivatives of `p_t` along a word are integrable over the times between `ε > 0`
and `L`. -/
theorem holWord_heat_integrable (q : List (Fin H)) (ε L : ℝ) (hε : 0 < ε)
    (I : Finset (Dir H T)) (x : Space H T) :
    IntegrableOn (fun t => holWord q (fun y => Form.coeff I propagatorP (y,t)) x) (Icc ε L) := by
  exact ((RadialHeat.slab_integrable (radialPower H T - q.length) (Space.esq x) hε
      (L := L)).ofReal.const_mul (wordNumerator q x * slabMultiplier I x)).congr
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      (holWord_heat_radial q I x (hε.trans_le ht.1)).symm)

namespace Graph

variable {n m : ℕ} (G : Graph n m)

/-- **The pullback along an edge of the derivatives of `P_ε^L`** has the coefficients of
`longKernel`, with the factor `heatWordFactor`, integrated over the time. -/
theorem jetPull_slab_coeff (e : Fin m) (q : List (Fin H)) (ε L : ℝ) (hε : 0 < ε)
    (I : Finset (PosDir n H T)) (x : Space H T) :
    Form.coeff I (G.jetPull e q (slabPropagator ε L)) x =
      ∫ t in Icc ε L, Grassmann.coeff I (heatWordFactor q t x • G.longKernel e t x) := by
  rw [jetPull_coeff]
  simp_rw [holWord_slab_integral q ε L hε,← integral_const_mul]
  rw [← integral_finsetSum _ (fun J _ => (holWord_heat_integrable q ε L hε J x).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [← G.jetPull_heat e q t (hε.trans_le ht.1) x]
  change _ = Form.coeff I (G.jetPull e q (fun y => propagatorP (y,t))) x
  rw [jetPull_coeff]
  rfl

end Graph
end HTProof
end
