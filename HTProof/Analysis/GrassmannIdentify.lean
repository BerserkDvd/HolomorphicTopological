module

public import HTProof.Analysis.CoeffHomogeneous
public import HTProof.Analysis.Leibniz

/-!
# Identifying generators under a Grassmann functional

Layer A. The map of indices can identify several generators. Its action on
products preserves their order, including the signs and zeros from repetitions.
-/

@[expose] public section

namespace HTProof.Grassmann

variable {J : Type*} [LinearOrder J] [Fintype J]

/-- Send each generator `θ j` to `θ (f j)`. -/
noncomputable def identify (f : J → J) : Grassmann J →ₐ[ℂ] Grassmann J :=
  ExteriorAlgebra.map ((Pi.basisFun ℂ J).constr ℂ fun j => Pi.single (f j) (1 : ℂ))

theorem identify_θ (f : J → J) (j : J) : identify f (θ j) = θ (f j) := by
  rw [identify, θ, ExteriorAlgebra.map_apply_ι, ← Pi.basisFun_apply, Module.Basis.constr_basis]
  rfl

/-- If a functional identifies generators at the right end of every product, it
identifies them everywhere. No degree condition on the functional is needed. -/
theorem apply_identify (f : J → J) (F : Grassmann J →ₗ[ℂ] ℂ)
    (h : ∀ x j, F (x * θ j) = F (x * θ (f j))) (a : Grassmann J) :
    F a = F (identify f a) := by
  have aux (l : List J) (x : Grassmann J) :
      F (x * (l.map θ).prod) = F (x * identify f (l.map θ).prod) := by
    induction l generalizing x with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons, List.prod_cons, map_mul (identify f), identify_θ, ← mul_assoc, ih, mul_assoc,
        θ_mul j, ← mul_assoc, h, mul_assoc, ← θ_mul]
  suffices F = F.comp (identify f).toLinearMap from DFunLike.congr_fun this a
  refine monomial.ext fun I => ?_
  rw [monomial_eq_prod_θ I rfl, List.ofFn_eq_map]
  simpa only [List.map_map, Function.comp_def, one_mul, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply] using aux ((List.finRange I.card).map (I.orderEmbOfFin rfl)) 1

end HTProof.Grassmann
