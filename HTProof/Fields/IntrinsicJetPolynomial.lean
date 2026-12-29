module

public import HTProof.Fields.IntrinsicJetWindow
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The condition for exchanging letters with a formal loop parameter

Layer F, for statement D8 of `SPEC.md`, section 7. The condition `Adjacent` depends on the
parameters `R` and on the loop parameter `ℏ`. `PolynomialExchange` is this condition for the
polynomials in one variable as parameters, with the variable as loop parameter.

* `symbol_map`: the sum over the matchings commutes with morphisms of the parameters.
* `specialize`: so `PolynomialExchange` implies `Adjacent` for all parameters and all values of `ℏ`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.WordSum
open scoped Classical
open Operator JetWord Koszul TensorProduct
set_option maxHeartbeats 900000
variable {ι κ R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  {n l h t r s : ℕ} (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (χ : Orientation) (hc : 0 < r+s) (ℏ : R)

/-- The sum over the matchings commutes with a morphism `f` of the parameters. -/
theorem symbol_map (f : R →ₐ[ℂ] S) (D : Finset (Fin (n+1)))
    (w : Fin l → Fin (n+1)) (a : Fin l → ι ⊕ κ) (U : Jets (Fin l) (h+r)) :
    f.toLinearMap.lTensor _ (symbol G A χ hc ℏ D w a U) =
      symbol G A χ hc (f ℏ) D w a U := by
  unfold symbol
  split
  · rw [LinearMap.comp_apply,LinearMap.comp_apply,← LinearMap.comp_apply,
      LinearMap.lTensor_comp_rTensor,← LinearMap.rTensor_comp_lTensor,LinearMap.comp_apply]
    apply congrArg
    rw [Momentum.wick,Momentum.wick,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold Momentum.contribution
    split
    · simp only [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.flip_apply,
        TensorProduct.mk_apply,map_smul,LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,
        mul_one,map_pow]
    · simp
  · simp

/-- The condition for exchanging letters with a formal loop parameter, for complex polynomials as
parameters. -/
def PolynomialExchange (n : ℕ) :=
  Adjacent G A χ hc (Polynomial.X : Polynomial ℂ) n

/-- **The condition with a formal loop parameter implies it for every loop parameter `ℏ`.** -/
theorem specialize (he : PolynomialExchange G A χ hc n) : Adjacent G A χ hc ℏ n := by
  intro D l w hw a y i j hij hv
  have h : symbol G A χ hc (Polynomial.X : Polynomial ℂ) D w (a ∘ Equiv.swap i j)
      (tensorJets (y ∘ Equiv.swap i j)) = exchange (Sum.elim G.odd A.odd) (a i) (a j) •
        symbol G A χ hc Polynomial.X D w a (tensorJets y) := he D w hw a y i j hij hv
  have hm := congrArg ((Polynomial.aeval ℏ : Polynomial ℂ →ₐ[ℂ] R).toLinearMap.lTensor
    (Local G.odd A r)) h
  simp only [map_smul,symbol_map,Polynomial.aeval_X] at hm
  exact hm

end HTProof.Pairing.Defect.Intrinsic.WordSum
end
