module

public import HTProof.Universal.LongPropagator
public import HTProof.Universal.EdgeForms

/-!
# The propagator of an edge as a pullback

Layer U, for statement D8 of `SPEC.md`, section 7. Let `p_t` be the coefficient of `dt` in the mixed
propagator on `ℂ^H × ℝ^T`. Its pullback along the difference of the positions of the two ends of an
edge is the coefficient `Graph.longKernel` of `dt` in the propagator of this edge, with the same
signs (`Graph.parametrixPull_heat`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Grassmann
open scoped Classical

namespace Grassmann

variable {I J M : Type}

/-- A map of Grassmann algebras commutes with `timeCoeff`. -/
theorem map_timeCoeff (F : Grassmann J →ₐ[ℂ] Grassmann M)
    (V : I → Grassmann J) (c : I → ℂ) (l : List I) :
    F (timeCoeff V c l) = timeCoeff (F ∘ V) c l := by
  induction l with
  | nil => simp [timeCoeff]
  | cons i l ih =>
    simp only [timeCoeff,map_sub,map_smul,map_mul,map_list_prod,List.map_map,Function.comp_apply,ih]

/-- Numerical factors can be taken out of an ordered product. -/
theorem prod_scaled_slots (V : I → Grassmann M) (s : I → ℂ) (l : List I) :
    (l.map fun i => s i • V i).prod = (l.map s).prod • (l.map V).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,ih,smul_mul_smul_comm]

/-- If the elements `V i` and their coefficients `c i` are multiplied by the same numbers `s i`, the
element `timeCoeff` is multiplied by the product of these numbers. -/
theorem timeCoeff_scale_slots (V : I → Grassmann M) (c s : I → ℂ) (l : List I) :
    timeCoeff (fun i => s i • V i) (fun i => s i * c i) l =
      (l.map s).prod • timeCoeff V c l := by
  induction l with
  | nil => simp [timeCoeff]
  | cons i l ih =>
    rw [timeCoeff,timeCoeff,ih,prod_scaled_slots]
    simp only [smul_sub,smul_smul,smul_mul_smul_comm,List.map_cons,List.prod_cons]
    congr 1
    rw [mul_assoc,mul_comm (c i),← mul_assoc]

end Grassmann

namespace Graph

variable {n m H T : ℕ} (G : Graph n m)

/-- The pullback of the differential of a direction is the difference of the differentials at the
two ends of the edge. -/
theorem parametrixPull_radialGen (e : Fin m) (i : Fin H ⊕ Fin T) :
    G.parametrixPull e (θ (radialGen i)) =
      ∑ v : Fin n, (G.lift.incidence e v : ℂ) • θ (toLex (v,toLex i) : PosDir n H T) := by
  rw [parametrixPull,θ,ExteriorAlgebra.map_apply_ι,← Pi.basisFun_apply,Module.Basis.constr_basis,
    parametrixVector]
  cases i <;> simp [radialGen,Dir.bar,Dir.real,map_sum,θ] <;> rfl

/-- The forms `edgeSpace` are the pullbacks of the differentials times a power of the time. -/
theorem edgeSpace_parametrixPull (e : Fin m) (t : ℝ) (i : Fin H ⊕ Fin T) :
    G.edgeSpace e t i = slotScale (e,i) (fun _ => t) • G.parametrixPull e (θ (radialGen i)) := by
  rw [edgeSpace,parametrixPull_radialGen]

/-- The coefficient `edgeTime t x i` is the function `radialLinear x i` divided by `t`, times the
factor `slotScale` of the direction `i` at the time `t`. -/
theorem edgeTime_radial (t : ℝ) (x : Space H T) (e : Fin m) (i : Fin H ⊕ Fin T) :
    edgeTime t x i = slotScale (e,i) (fun _ => t) * ((t : ℂ)⁻¹ * radialLinear x i) := by
  cases i with
  | inl a =>
    simp only [edgeTime,slotScale,radialLinear,yCoord,div_eq_mul_inv]
    ring
  | inr b =>
    simp only [edgeTime,slotScale,radialLinear,sCoord,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
    ring

/-- **The pullback of `p_t` along an edge is `longKernel`.** -/
theorem parametrixPull_heat (e : Fin m) (t : ℝ) (ht : 0 < t) (x : Space H T) :
    G.parametrixPull e (propagatorP (x,t)) = G.longKernel e t x := by
  rw [propagatorP_radial x ht,longKernel]
  simp only [map_smul]
  -- Expand the scalar scaling of each of the ordered spatial slots.
  rw [funext (G.edgeSpace_parametrixPull e t),funext (edgeTime_radial t x e),
    timeCoeff_scale_slots]
  have he : (compList H T).map (fun i => slotScale (e,i) (fun _ => t)) =
      (List.replicate H ((t : ℂ)⁻¹) ++ List.replicate T (((Real.sqrt t)⁻¹ : ℝ) : ℂ)) := by
    simp [compList,List.map_append,List.map_map,Function.comp_def,slotScale]
  rw [he,List.prod_append,List.prod_replicate,List.prod_replicate]
  have hc : timeCoeff (fun i => G.parametrixPull e (θ (radialGen i)))
      (fun i => (t : ℂ)⁻¹ * radialLinear x i) (compList H T) =
      (t : ℂ)⁻¹ • G.parametrixPull e (radialForm x) := by
    rw [show (fun i => G.parametrixPull e (θ (radialGen i))) =
      G.parametrixPull e ∘ (θ ∘ radialGen) from rfl,← map_timeCoeff]
    rw [timeCoeff_scale,map_smul]
    rfl
  rw [hc,smul_smul,smul_smul]
  have hw : weightAt 0 (x,t) = propagatorWeight (x,t) := by
    simp [weightAt,propagatorWeight]
  rw [hw,weight_radial x ht,radialPower_eq H T ht]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow]
  congr 1
  ring

end Graph
end HTProof
end
