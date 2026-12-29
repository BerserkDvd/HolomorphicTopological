module

public import HTProof.Fields.QuantumFlow

/-!
# Rescaling an odd parameter

Layer D, for statement D8 of `SPEC.md`, section 7. The substitution of `a θ` for the odd parameter
`θ`, with a complex number `a`, is a change of the parameters `R[θ]` (`scale`). It maps the coupling
`x + θ z` to `x + θ (a z)` (`scale_shift`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Deformation

open Operator TensorProduct OddExtension
open Quantum (Change transport)
open scoped Classical

set_option maxHeartbeats 800000

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T h : ℕ} (G : PairingData ι H T) (P : Parameters R)

/-- The homomorphism `b + c θ ↦ b + a c θ` of the algebra `R[θ]`. -/
def scaleAlg (a : ℂ) : Ext P.parity →ₐ[ℂ] Ext P.parity where
  toFun x := pair P.parity (body P.parity x) (a • coeff P.parity x)
  map_zero' := by rw [map_zero,map_zero,smul_zero,pair_base,map_zero]
  map_one' := by rw [body_one,coeff_one,smul_zero,pair_base,map_one]
  map_add' _ _ := by
    apply ext_pair P.parity <;> simp only [map_add,body_pair,coeff_pair,smul_add]
  map_mul' _ _ := by
    apply ext_pair P.parity <;> simp only [body_pair,coeff_pair,body_mul,coeff_mul,
      smul_add,smul_mul_assoc,mul_smul_comm]
  commutes' z := by
    rw [← (base P.parity).commutes,body_base,coeff_base,smul_zero,pair_base]

/-- The substitution of `a θ` for `θ` does not change the elements without `θ`. -/
theorem scale_base (a : ℂ) (x : R) :
    scaleAlg P a (base P.parity x) = base P.parity x := by
  change pair _ _ _ = _
  rw [body_base,coeff_base,smul_zero,pair_base]

/-- The substitution of `a θ` for `θ` maps `x θ` to `a x θ`. -/
theorem scale_mark (a : ℂ) (x : R) :
    scaleAlg P a (mark P.parity x) = a • mark P.parity x := by
  apply ext_pair P.parity
  · exact (body_pair _ _ _).trans (by rw [map_smul,body_mark,smul_zero])
  · exact (coeff_pair _ _ _).trans (map_smul _ _ _).symm

/-- **The substitution of `a θ` for the odd parameter `θ`**, as a change of the parameters. -/
def scale (a : ℂ) : Change P.extend P.extend where
  alg := scaleAlg P a
  ideal x hx := by
    change body _ (pair P.parity _ _) ∈ P.ideal
    rw [body_pair]
    exact hx
  graded x := by
    change parity P.parity (pair _ _ _) =
      pair _ (body _ (parity P.parity x)) (a • coeff _ (parity P.parity x))
    apply ext_pair P.parity <;>
      simp only [body_parity,body_pair,coeff_parity,coeff_pair,map_smul,smul_neg]
  hbar := scale_base P a _

/-- **The coupling `x + θ z` becomes `x + θ (a z)`.** -/
theorem scale_shift (a : ℂ) (x : G.SpaceAt P (H+T)) (z : G.SpaceAt P (H+T+1)) :
    transport G (scale P a) (G.shiftCoupling P x z) = G.shiftCoupling P x (a • z) := by
  have hb (y : In G.odd H ⊗[ℂ] R) :
      (scaleAlg P a).toLinearMap.lTensor _ ((base P.parity).toLinearMap.lTensor _ y) =
        (base P.parity).toLinearMap.lTensor _ y ∧
      (scaleAlg P a).toLinearMap.lTensor _ ((mark P.parity).lTensor _ y) =
        a • (mark P.parity).lTensor _ y := by
    induction y using TensorProduct.inductionOn with
    | tmul v r =>
      simp only [LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,scale_base,scale_mark,
        TensorProduct.tmul_smul,and_self]
    | add b c h k => simp only [map_add,smul_add,h.1,h.2,k.1,k.2,and_self]
  apply Subtype.ext
  change (scaleAlg P a).toLinearMap.lTensor _ (G.shiftCoupling P x z).val = _
  simp only [PairingData.shiftCoupling,PairingData.moveTheta_val,map_add,map_smul,
    Submodule.coe_smul,(hb x.val).1,(hb z.val).2]
  rw [smul_comm]

end HTProof.Pairing.Deformation

end
