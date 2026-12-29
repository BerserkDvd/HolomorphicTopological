module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Supertraces

Layer A of `SPEC.md`: no graph and no field appears here. The supertrace `Str(A)` of a matrix, for
basis vectors with parities, is the trace over the even basis vectors minus the trace over the odd
ones (`superTrace`). It is symmetric, `Str(A B) = Str(B A)`, if one of the matrices preserves the
parity (`superTrace_comm`). For a linear map `ρ` to matrices `superForm` is the bilinear form
`Str(ρ(x) ρ(y))`.
-/

@[expose] public section
noncomputable section

namespace HTProof

section SuperTrace

variable {κ : Type*} [Fintype κ] (o : κ → Bool)

/-- The supertrace of a matrix, for basis vectors with the parities `o`: the sum of the diagonal
entries, with the sign `-1` for the odd ones. -/
def superTrace : Matrix κ κ ℂ →ₗ[ℂ] ℂ where
  toFun A := ∑ j, (-1) ^ (o j).toNat * A j j
  map_add' A B := by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply, mul_left_comm c]

theorem superTrace_apply (A : Matrix κ κ ℂ) :
    superTrace o A = ∑ j, (-1) ^ (o j).toNat * A j j := rfl

variable {o}

/-- The supertrace is symmetric, if one of the matrices is even. -/
theorem superTrace_comm {A B : Matrix κ κ ℂ} (hA : ∀ i j, A i j ≠ 0 → o i = o j) :
    superTrace o (A * B) = superTrace o (B * A) := by
  simp only [superTrace_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : A j k = 0
  · simp [h0]
  · rw [hA j k h0, mul_comm (A j k)]

/-- The bilinear form `Str(ρ(x) ρ(y))`. -/
def superForm {L : Type*} [AddCommGroup L] [Module ℂ L] (o : κ → Bool) (ρ : L →ₗ[ℂ] Matrix κ κ ℂ) :
    LinearMap.BilinForm ℂ L :=
  ((LinearMap.mul ℂ (Matrix κ κ ℂ)).compr₂ (superTrace o)).compl₁₂ ρ ρ

theorem superForm_apply {L : Type*} [AddCommGroup L] [Module ℂ L] (ρ : L →ₗ[ℂ] Matrix κ κ ℂ)
    (x y : L) : superForm o ρ x y = superTrace o (ρ x * ρ y) := rfl

/-- The supertrace of a block diagonal matrix, for an even and an odd block. -/
theorem superTrace_blocks {β₀ β₁ : Type*} [Fintype β₀] [Fintype β₁] (A : Matrix β₀ β₀ ℂ)
    (D : Matrix β₁ β₁ ℂ) : superTrace (Sum.isRight : β₀ ⊕ β₁ → Bool)
      (Matrix.fromBlocks A 0 0 D) = A.trace - D.trace := by
  rw [superTrace_apply, Fintype.sum_sum_type, Matrix.trace, Matrix.trace, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  simp

end SuperTrace

end HTProof
end
