module

public import HTProof.Fields.VariationalDerivative

/-!
# Operators in the letters from a set

Layer F, for statements F2 (section 4), D12 and D13 (section 7) of `SPEC.md`. `letterAlgebra odd H
S` is the algebra of the local operators in the letters from a set `S`, with all their derivatives.
The derivatives of such an operator in the jets of a letter which is not in `S` are zero, and so is
its variational derivative (`Operator.partialJet_absent`, `Operator.euler_absent`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open scoped Classical

open Operator

variable {ν : Type}

/-- The operators in the letters from the set `S`. -/
abbrev letterAlgebra (odd : ν → Bool) (H : ℕ) (S : Set ν) : Subalgebra ℂ (Alg odd H) :=
  Algebra.adjoin ℂ {y | ∃ i ∈ S, ∃ p, jet odd i p = y}

/-- All local operators are polynomials in all letters. -/
theorem letterAlgebra_univ {ν : Type} (o : ν → Bool) (H : ℕ) : letterAlgebra o H Set.univ = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  induction x using Operator.induction with
  | c z => exact Subalgebra.algebraMap_mem _ z
  | j i p => exact Algebra.subset_adjoin ⟨i, trivial, p, rfl⟩
  | mul x y hx hy => exact mul_mem (hx trivial) (hy trivial)
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

namespace Operator

variable {ι : Type} {H : ℕ} (odd : ι → Bool) {φ : Alg odd H}

/-- An operator in the letters from `S` is an operator in the letters from every larger set. -/
theorem letterAlgebra_mono {S S' : Set ι} (h : ∀ i ∈ S, i ∈ S') (hφ : φ ∈ letterAlgebra odd H S) :
    φ ∈ letterAlgebra odd H S' :=
  Algebra.adjoin_mono (by
    rintro _ ⟨i, hi, p, rfl⟩
    exact ⟨i, h i hi, p, rfl⟩) hφ

end Operator

/-! ### Letters which do not occur -/

/-- The derivative in a jet of a letter which does not occur is zero. -/
theorem Operator.partialJet_absent {ι : Type} {H : ℕ} (odd : ι → Bool) (a : ι) (p : Fin H → ℕ)
    {x : Alg odd H} (hx : x ∈ Algebra.adjoin ℂ {y | ∃ i ∈ {i | i ≠ a}, ∃ q, jet odd i q = y}) :
    partialJet odd a p x = 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, q, rfl⟩ := hx
    rw [partialJet_jet, ite_eq_right fun h => hi h.1]
  | algebraMap z => exact partialJet_scalar _ _ _ _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [partialJet_mul, hx, hy, zero_mul, mul_zero, add_zero]

/-- The variational derivative in a letter which does not occur is zero. -/
theorem Operator.euler_absent {ι : Type} {H : ℕ} (odd : ι → Bool) (a : ι) {x : Alg odd H}
    (hx : x ∈ Algebra.adjoin ℂ {y | ∃ i ∈ {i | i ≠ a}, ∃ q, jet odd i q = y}) :
    euler odd a x = 0 := by
  rw [euler_partial _ _ _ fun p _ => partialJet_absent odd a p hx, partialJet_absent odd a 0 hx]

end HTProof.Pairing
end
