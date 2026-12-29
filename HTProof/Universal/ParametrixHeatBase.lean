module

public import HTProof.Universal.ParametrixHeatJets

/-!
# The heat kernel of an edge as a pullback

Layer U, for statement D8 of `SPEC.md`, section 7. Let `K_t` be the part without `dt` of the mixed
propagator, the heat kernel. Its pullback along the difference of the positions of the two ends of
an edge is the part `Graph.longBase` of the propagator of this edge
(`Graph.parametrixPull_heatBase`). The holomorphic derivatives of `K_t` along a word give the factor
`heatWordFactor` (`Graph.jetPull_heatBase`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open Grassmann
open scoped Classical

variable {H T : ℕ}

/-- The coefficients of the heat kernel are constants times a function of `|y|²` and `t`. -/
theorem heatBaseCoeff_eq (I : Finset (Dir H T)) (t : ℝ) (ht : 0 < t) :
    (fun y : Space H T => Form.coeff I propagatorK (y,t)) =
      fun y => (((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ) *
        Grassmann.coeff I (heatTopForm H T)) *
        (RadialHeat.density (radialPower H T + 1) (Space.esq y) t : ℂ) := by
  funext y
  rw [Form.coeff,heatK_radial y ht,map_smul,smul_eq_mul,heatScalar]
  ring

/-- The coefficients of the heat kernel are smooth functions of the position. -/
theorem heatBaseCoeff_smooth (I : Finset (Dir H T)) (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Space H T => Form.coeff I propagatorK (y,t)) := by
  rw [heatBaseCoeff_eq I t ht]
  exact contDiff_const.mul (heatDensity_smooth _ t ht)

/-- The holomorphic derivative `∂/∂x_a` of the heat kernel is its product with `-x̄_a/t`. -/
theorem holDir_heatBase_coeff (a : Fin H) (I : Finset (Dir H T)) (x : Space H T)
    {t : ℝ} (ht : 0 < t) :
    holDir a (fun y => Form.coeff I propagatorK (y,t)) x =
      -yCoord a (x,t) * Form.coeff I propagatorK (x,t) := by
  rw [heatBaseCoeff_eq I t ht,holDir,Frame.deriv_mul _ _
    (differentiableAt_const _) ((heatDensity_smooth _ t ht).differentiable (by simp) x),
    Frame.deriv_const,zero_mul,zero_add]
  change _ * holDir a (fun y => (RadialHeat.density (radialPower H T + 1) (Space.esq y) t : ℂ)) x = _
  rw [holDir_density a _ x ht,congrFun (heatBaseCoeff_eq I t ht) x]
  ring

/-- The holomorphic derivatives of the heat kernel along a word are its product with
`heatWordFactor`. -/
theorem holWord_heatBase (q : List (Fin H)) (I : Finset (Dir H T))
    {t : ℝ} (ht : 0 < t) :
    holWord q (fun y : Space H T => Form.coeff I propagatorK (y,t)) =
      fun y => heatWordFactor q t y * Form.coeff I propagatorK (y,t) := by
  induction q with
  | nil => funext y; simp [holWord,heatWordFactor]
  | cons a q ih =>
    change holDir a (holWord q (fun y => Form.coeff I propagatorK (y,t))) = _
    rw [ih]; funext x
    unfold holDir
    rw [Frame.deriv_mul _ _ ((heatWordFactor_smooth q t).differentiable (by simp) x)
      ((heatBaseCoeff_smooth I t ht).differentiable (by simp) x)]
    change holDir a (heatWordFactor q t) x * _ + _ *
      holDir a (fun y => Form.coeff I propagatorK (y,t)) x = _
    rw [holDir_heatWordFactor,holDir_heatBase_coeff a I x ht,zero_mul,zero_add]
    simp only [heatWordFactor,List.map_cons,List.prod_cons]
    ring

namespace Graph
variable {n m : ℕ} (G : Graph n m)

/-- **The pullback of the heat kernel along an edge is `longBase`.** -/
theorem parametrixPull_heatBase (e : Fin m) (t : ℝ) (x : Space H T) :
    G.parametrixPull e (propagatorK (x,t)) = G.longBase e t x := by
  rw [propagatorK_eq,longBase,funext (G.edgeSpace_parametrixPull e t),prod_scaled_slots]
  have he : (compList H T).map (fun i => slotScale (e,i) (fun _ => t)) =
      (List.replicate H ((t : ℂ)⁻¹) ++ List.replicate T (((Real.sqrt t)⁻¹ : ℝ) : ℂ)) := by
    simp [compList,List.map_append,List.map_map,Function.comp_def,slotScale]
  rw [he,List.prod_append,List.prod_replicate,List.prod_replicate,map_smul,smul_smul]
  have hw : weightAt 0 (x,t) = propagatorWeight (x,t) := by
    simp [weightAt,propagatorWeight]
  rw [hw,mul_assoc]
  congr 1
  change G.parametrixPull e (heatTopForm H T) = _
  rw [heatTop_radialList,map_list_prod,List.map_map]
  rfl

/-- The pullback of the derivatives of the heat kernel along a word is `longBase` times
`heatWordFactor`. -/
theorem jetPull_heatBase (e : Fin m) (q : List (Fin H)) (t : ℝ) (ht : 0 < t)
    (x : Space H T) :
    G.jetPull e q (fun y => propagatorK (y,t)) x =
      heatWordFactor q t x • G.longBase e t x := by
  have he : holJetForm q (fun y => propagatorK (y,t)) x =
      heatWordFactor q t x • propagatorK (x,t) := by
    refine Grassmann.monomial.ext_elem fun I => ?_
    change Form.coeff I (holJetForm q (fun y => propagatorK (y,t))) x = Grassmann.coeff I (heatWordFactor q t x • propagatorK (x,t))
    rw [holJetForm_coeff,map_smul,smul_eq_mul]
    exact congrFun (holWord_heatBase q I ht) x
  rw [jetPull,he,map_smul,G.parametrixPull_heatBase e t x]

end Graph
end HTProof
end
