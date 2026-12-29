module

public import HTProof.Analysis.HomogeneousElements
public import HTProof.Universal.HeatProfile

/-!
# The propagator between two scales

Layer U of `SPEC.md`. No field appears here. The propagator `slabPropagator ε L` contains the times
between `ε > 0` and `L`.

* Its components are absolutely convergent integrals over the times (`slabPropagator_coeff`,
  `slab_density_integrable`), and so are its values under linear maps (`linear_slabPropagator`).
* All its components have the parity of `H+T-1` (`slabPropagator_parity`).
* The reflection of the position and of its differentials multiplies it by `(-1)^(H+T)`
  (`dilate_slabPropagator`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Grassmann MeasureTheory Set
open scoped Classical

variable {H T : ℕ}

/-- The components of the propagator between two scales are integrals over the times. -/
theorem slabPropagator_coeff (ε L : ℝ) (I : Finset (Dir H T)) (x : Space H T) :
    Form.coeff I (slabPropagator ε L) x = ∫ t in Icc ε L, Form.coeff I propagatorP (x, t) := by
  rw [slabPropagator, Form.coeff_ofCoeff]

/-- These integrals converge absolutely. -/
theorem slab_density_integrable (ε L : ℝ) (hε : 0 < ε) (I : Finset (Dir H T))
    (x : Space H T) :
    IntegrableOn (fun t => Form.coeff I propagatorP (x, t)) (Icc ε L) := by
  refine ((RadialHeat.slab_integrable (radialPower H T) (Space.esq x) hε (L := L)).ofReal.const_mul
    (slabMultiplier I x)).congr ?_
  refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
  change _ = Form.coeff I propagatorP (x, t)
  exact (congrFun (slab_density_eq I t (hε.trans_le ht.1)) x).symm

/-- The product of the generators of all directions has the degree `H+T`. -/
theorem heatTopForm_parity : HasParity (H+T) (heatTopForm H T) := by
  unfold heatTopForm
  convert hasParity_θprod (Dir.spaceList : List (Dir H T)) using 1
  simp [Dir.spaceList]

/-- The form of the propagator has the parity of `H+T-1`. -/
theorem radialForm_parity (hd : 0 < H+T) (x : Space H T) :
    HasParity (H+T-1) (radialForm x) := by
  rw [radialForm, ← radial_contract_list, ← heatTop_radialList]
  refine HasParity.sum _ _ fun i _ => ?_
  have hh : HasParity ((H+T-1)+1) (heatTopForm H T) := by
    simpa only [Nat.sub_add_cancel hd] using (heatTopForm_parity (H := H) (T := T))
  exact (hh.contract (radialGen i)).smul _

/-- The propagator between two scales has the parity of `H+T-1`. -/
theorem slabPropagator_parity (hd : 0 < H+T) (ε L : ℝ) (hε : 0 < ε) (x : Space H T) :
    HasParity (H+T-1) (slabPropagator ε L x) := by
  rw [slabPropagator_radial ε L hε x]
  exact (radialForm_parity hd x).smul _

variable {ε : ℝ} (hε : 0 < ε) (L : ℝ)

include hε

/-- A linear function of the propagator between two scales is an integral over the times. -/
theorem linear_slabPropagator (F : Grassmann (Dir H T) →ₗ[ℂ] ℂ) (x : Space H T) :
    F (slabPropagator ε L x) = ∫ τ in Set.Icc ε L, F (propagatorP (x, τ)) := by
  have h1 (v : Grassmann (Dir H T)) : F v = ∑ I, coeff I v * F (monomial I) := by
    conv_lhs => rw [← monomial.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  have h2 (I) : IntegrableOn (fun τ => coeff I (propagatorP (x, τ))) (Set.Icc ε L) :=
    slab_density_integrable ε L hε I x
  simp only [h1 (propagatorP _)]
  rw [integral_finsetSum _ fun I _ => (h2 I).mul_const _, h1]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_mul_const]
  exact congrArg (· * _) (slabPropagator_coeff ε L I x)

/-- The reflection of the position and of its differentials multiplies the propagator by
`(-1)^(H+T)`. -/
theorem dilate_slabPropagator (hd : 0 < H+T) (x : Space H T) :
    dilate (-1) (slabPropagator ε L (-x)) = (-1 : ℂ) ^ (H+T) • slabPropagator ε L x := by
  have h1 : radialForm (-x) = (-1 : ℂ) • radialForm x := by
    rw [radialForm, radialForm, ← timeCoeff_scale]
    refine congrArg (timeCoeff _ · _) (funext fun i => ?_)
    rcases i with a | b <;> simp [radialLinear]
    ring
  have h2 : Space.esq (-x) = Space.esq x := by simp [Space.esq]
  have h3 : slabPropagator ε L (-x) = (-1 : ℂ) • slabPropagator ε L x := by
    rw [slabPropagator_radial ε L hε, slabPropagator_radial ε L hε, h1, h2, smul_comm]
  have h4 : HasParity (H+T-1) (slabPropagator ε L x) := slabPropagator_parity hd ε L hε x
  rw [h3, map_smul, h4, smul_smul, ← pow_succ', Nat.sub_add_cancel hd]

end HTProof
end
