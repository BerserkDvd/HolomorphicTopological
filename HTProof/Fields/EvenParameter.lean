module

public import HTProof.Fields.TangentIdeal

/-!
# The product of two new odd parameters

Layer F, for statement D5 of `SPEC.md`: the algebra of the parameters. An even parameter commutes
with all parameters (`Parameters.commute_even`). In the algebra `R[θ][θ']` with two new odd
parameters let `P.dual` be their product, which is even and has the square zero. Multiplication by
`P.dual` is the same as multiplication by `θ` and then by `θ'` from the right
(`Parameters.dual_base`, `Parameters.dual_tensor`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator TensorProduct
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

open OddExtension

namespace Parameters

/-- **Even parameters commute with all parameters.** -/
theorem commute_even (P : Parameters R) {s : R} (hs : P.parity s = s) (r : R) :
    Commute s r := by
  have h : eigen P.parity 0 s := by simp [eigen,hs]
  have he := P.graded h (sum_parts _ P.invol r).1
  have ho := P.graded h (sum_parts _ P.invol r).2
  simp only [interchange,zero_mul,pow_zero,one_smul,mul_add,add_mul,mul_sub,sub_mul] at he ho
  change s*r = r*s
  apply smul_right_injective (M := R) (show (2 : ℂ) ≠ 0 by norm_num)
  change (2 : ℂ) • (s*r) = (2 : ℂ) • (r*s)
  rw [two_smul ℂ,two_smul ℂ]
  calc
    _ = (s*r + s*P.parity r) + (s*r - s*P.parity r) := by abel
    _ = _ := (congrArg₂ (· + ·) he ho).trans (by abel)

/-- The product of the two new odd parameters. -/
def dual (P : Parameters R) := mark P.extend.parity (gen P.parity)

/-- It is even. -/
theorem dual_even (P : Parameters R) : P.extend.extend.parity P.dual = P.dual := by
  change OddExtension.parity _ (mark P.extend.parity (gen P.parity)) = _
  rw [parity_mark,show P.extend.parity (gen P.parity) = -gen P.parity from parity_gen _,
    map_neg]
  exact neg_neg P.dual

/-- Its square is zero. -/
theorem dual_square (P : Parameters R) : P.dual^2 = 0 := by
  rw [sq]
  apply ext_pair P.extend.parity
  simp only [dual,body_mul,body_mark,map_zero,zero_mul]
  simp only [dual,coeff_mul,body_mark,map_zero,zero_mul,mul_zero,zero_add]

/-- Multiplication of an element of `R` by it is multiplication by the two odd parameters, one after
the other. -/
theorem dual_base (P : Parameters R) (r : R) :
    P.dual * base P.extend.parity (base P.parity r) =
      mark P.extend.parity (mark P.parity r) := by
  rw [(P.extend.extend.commute_even P.dual_even _).eq]
  apply ext_pair P.extend.parity
  · rw [dual,body_mul,body_mark,body_mark,mul_zero]
  · rw [dual,coeff_mul,body_base,coeff_base,coeff_mark,coeff_mark,zero_mul,add_zero]
    rfl

/-- The same for elements of a space with coefficients in `R`. -/
theorem dual_tensor (P : Parameters R) {M : Type} [AddCommGroup M] [Module ℂ M]
    (x : M ⊗[ℂ] R) :
    (LinearMap.mulLeft ℂ P.dual).lTensor _
      ((base P.extend.parity).toLinearMap.lTensor _ ((base P.parity).toLinearMap.lTensor _ x)) =
    (mark P.extend.parity).lTensor _ ((mark P.parity).lTensor _ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v r =>
    simp only [LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,LinearMap.mulLeft_apply,dual_base]
  | add x y hx hy => simp only [map_add,hx,hy]

end Parameters

end HTProof.Pairing
end
