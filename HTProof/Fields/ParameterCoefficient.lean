module

public import HTProof.Fields.CouplingSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Detecting the parameter subspace by scalar coefficients

Layer F, for F3 and D4. No finite-dimensionality of the parameter
algebra is required. Test the second tensor factor against linear
functionals vanishing on the prescribed subspace.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open TensorProduct
open scoped Classical

variable {M N V : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
  [Module ℂ M] [Module ℂ N] [Module ℂ V]

def parameterCoeff (p : Module.Dual ℂ V) : M ⊗[ℂ] V →ₗ[ℂ] M :=
  (TensorProduct.rid ℂ M).toLinearMap.comp (p.lTensor M)

theorem parameterCoeff_tmul (p : Module.Dual ℂ V) (x : M) (y : V) :
    parameterCoeff p (x ⊗ₜ[ℂ] y) = p y • x := by
  rw [parameterCoeff,LinearMap.comp_apply,LinearMap.lTensor_tmul,LinearEquiv.coe_coe,rid_tmul]

theorem parameterCoeff_map (f : M →ₗ[ℂ] N) (p : Module.Dual ℂ V) (z : M ⊗[ℂ] V) :
    f (parameterCoeff p z) = parameterCoeff p (f.rTensor V z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rw [LinearMap.rTensor_tmul,parameterCoeff_tmul,parameterCoeff_tmul,map_smul]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

theorem parameterCoeff_ext {z : M ⊗[ℂ] V} (h : ∀ p, parameterCoeff p z = 0) : z = 0 := by
  let b := Module.Free.chooseBasis ℂ M
  let c := Module.Free.chooseBasis ℂ V
  apply (b.tensorProduct c).ext_elem
  rintro ⟨i,j⟩
  have he (u : M ⊗[ℂ] V) :
      (b.tensorProduct c).repr u (i,j) = b.repr (parameterCoeff (c.coord j) u) i := by
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
      rw [Module.Basis.tensorProduct_repr_tmul_apply,parameterCoeff_tmul,map_smul,
        Finsupp.smul_apply,Module.Basis.coord_apply]
    | add a b ha hb =>
      simp only [map_add,Finsupp.add_apply,ha,hb]
  rw [he,h,map_zero,map_zero]
  rfl

theorem parameterCoeff_range (S : Submodule ℂ V) {z : M ⊗[ℂ] V}
    (h : ∀ p : Module.Dual ℂ V, (∀ y ∈ S, p y = 0) → parameterCoeff p z = 0) :
    z ∈ LinearMap.range (S.subtype.lTensor M) := by
  obtain ⟨f,hf⟩ := S.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    S.subtype_injective)
  refine ⟨f.lTensor M z,Eq.symm (sub_eq_zero.mp (parameterCoeff_ext fun p => ?_))⟩
  let q := p - (p.comp S.subtype).comp f
  have he (y : V) (hy : y ∈ S) : q y = 0 := by
    have hh : f y = ⟨y,hy⟩ := DFunLike.congr_fun hf (⟨y,hy⟩ : S)
    simp [q,hh]
  suffices ∀ u : M ⊗[ℂ] V, parameterCoeff p (u - S.subtype.lTensor M (f.lTensor M u)) =
      parameterCoeff q u by rw [this,h _ he]
  intro u
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [map_sub,LinearMap.lTensor_tmul,parameterCoeff_tmul,q,
      LinearMap.sub_apply,LinearMap.comp_apply,sub_smul]
  | add a b ha hb =>
    rw [map_add,map_add,add_sub_add_comm,map_add,ha,hb,map_add]

end HTProof.Pairing
end
