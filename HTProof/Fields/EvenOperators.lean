module

public import HTProof.Analysis.TensorCoefficients
public import HTProof.Fields.QuantumOddSum

/-!
# Elements with even coefficients

Layer F, for statement D12 of `SPEC.md`. The coefficients of an element of `M ⊗ R` are
even if the parity of the parameters does not change it (`HasEvenCoefficients`). Such an element is
a sum of elements `m ⊗ r` with even parameters `r` (`HasEvenCoefficients.induction`). This property
is preserved by linear maps on `M` (`HasEvenCoefficients.map`) and by changes of the parameters
(`HasEvenCoefficients.change`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct
open scoped Classical

variable {M N R : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [Ring R]
  [Algebra ℂ R] {P : Parameters R}

/-- A change of the parameters maps even parameters to even parameters. -/
theorem Quantum.Change.even {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V}
    (f : Quantum.Change P Q) {r : R} (hr : P.parity r = r) : Q.parity (f.alg r) = f.alg r :=
  (f.graded r).trans (congrArg f.alg hr)

/-- **The coefficients of an element of `M ⊗ R` are even** if the parity of the parameters, applied
to the coefficients, does not change the element. -/
def HasEvenCoefficients (P : Parameters R) (O : M ⊗[ℂ] R) : Prop :=
  P.parity.toLinearMap.lTensor M O = O

/-- An element with one even coefficient. -/
theorem hasEvenCoefficients_tmul (m : M) {r : R} (hr : P.parity r = r) :
    HasEvenCoefficients P (m ⊗ₜ[ℂ] r) := congrArg (m ⊗ₜ[ℂ] ·) hr

/-- An element of `M` has the coefficient one, which is even. -/
theorem hasEvenCoefficients_one (m : M) : HasEvenCoefficients P (m ⊗ₜ[ℂ] 1) :=
  hasEvenCoefficients_tmul m (map_one _)

namespace HasEvenCoefficients

variable {O : M ⊗[ℂ] R} (hO : HasEvenCoefficients P O)

include hO

/-- **An element with even coefficients** is a sum of elements `m ⊗ r` with even parameters `r`. -/
theorem induction {p : M ⊗[ℂ] R → Prop} (h1 : ∀ m r, P.parity r = r → p (m ⊗ₜ[ℂ] r))
    (h2 : ∀ x y, p x → p y → p (x + y)) : p O := by
  have h3 (x : M ⊗[ℂ] R) : p ((2 : ℂ)⁻¹ • (x + P.parity.toLinearMap.lTensor M x)) := by
    induction x using TensorProduct.inductionOn with
    | tmul m r =>
      have h4 : (2 : ℂ)⁻¹ • (m ⊗ₜ[ℂ] r + P.parity.toLinearMap.lTensor M (m ⊗ₜ[ℂ] r)) =
          m ⊗ₜ[ℂ] ((2 : ℂ)⁻¹ • (r + P.parity r)) := by
        rw [LinearMap.lTensor_tmul, tmul_smul, tmul_add]
        rfl
      rw [h4]
      exact h1 _ _ (by rw [map_smul, map_add, P.invol r, add_comm])
    | add x y hx hy =>
      rw [map_add, add_add_add_comm, smul_add]
      exact h2 _ _ hx hy
  have h4 := h3 O
  rwa [show P.parity.toLinearMap.lTensor M O = O from hO, ← two_smul ℂ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul] at h4

/-- The multiplication of the coefficients by an even parameter. -/
theorem coeffMul {r : R} (hr : P.parity r = r) :
    HasEvenCoefficients P (HTProof.coeffMul M r O) := by
  refine hO.induction (p := fun O => HasEvenCoefficients P (HTProof.coeffMul M r O))
    (fun m s hs => ?_) fun x y hx hy => ?_
  · exact hasEvenCoefficients_tmul m (by rw [LinearMap.mul_apply', map_mul, hr, hs])
  · rw [HasEvenCoefficients, map_add, map_add, hx, hy]

/-- The image under a linear map on `M` has even coefficients. -/
theorem map (g : M →ₗ[ℂ] N) : HasEvenCoefficients P (g.rTensor R O) := by
  refine hO.induction (p := fun O => HasEvenCoefficients P (g.rTensor R O))
    (fun m r hr => hasEvenCoefficients_tmul (g m) hr) fun x y hx hy => ?_
  rw [HasEvenCoefficients, map_add, map_add, hx, hy]

/-- A change of the parameters maps even coefficients to even coefficients. -/
theorem change {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Quantum.Change P Q) :
    HasEvenCoefficients Q (f.alg.toLinearMap.lTensor M O) := by
  refine hO.induction (p := fun O => HasEvenCoefficients Q (f.alg.toLinearMap.lTensor M O))
    (fun m r hr => hasEvenCoefficients_tmul m (f.even hr)) fun x y hx hy => ?_
  rw [HasEvenCoefficients, map_add, map_add, hx, hy]

end HasEvenCoefficients

end HTProof.Pairing
end
