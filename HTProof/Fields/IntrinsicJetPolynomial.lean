module

public import HTProof.Fields.IntrinsicJetExchange
public import Mathlib.Algebra.Polynomial.Roots

/-!
# A single coefficient algebra for testing exchange

There is no need to vary the Artin algebra or choose coupling
presentations in the exchange problem. A formal loop variable suffices.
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

def PolynomialExchange (n : ℕ) :=
  Adjacent G A χ hc (Polynomial.X : Polynomial ℂ) n

theorem specialize (he : PolynomialExchange G A χ hc n) : Adjacent G A χ hc ℏ n := by
  intro D l w hw a y i j hij hv
  have hm := congrArg ((Polynomial.aeval ℏ : Polynomial ℂ →ₐ[ℂ] R).toLinearMap.lTensor
    (Local G.odd A r)) (he D w hw a y i j hij hv)
  simpa only [map_smul,symbol_map,Polynomial.aeval_X] using hm

end HTProof.Pairing.Defect.Intrinsic.WordSum
end
