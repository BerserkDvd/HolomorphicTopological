module

public import HTProof.Analysis.ReversedPairs

/-!
# Top coefficients under a bijection of ordered sets

Layer A, for statement U4 of `SPEC.md`. A bijection between two ordered sets changes the coefficient
of the product of all generators by the sign `(-1)^k` with the number `k` of the pairs whose order
it reverses (`bijection_top`). The two sets can be different types. This is the case of all
generators in `coeff_ext_injective`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Grassmann
open scoped Classical

variable {A B : Type} [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B]

/-- The number of the pairs of elements whose order is reversed by a bijection. -/
def reversals (e : A ≃ B) : ℕ :=
  ∑ i, ∑ j, if j < i ∧ e i < e j then 1 else 0

omit [Fintype B] [LinearOrder B] in
/-- Relabelling by the inverse of a bijection. -/
theorem relabel_symm (e : A ≃ B) : relabel (⇑e.symm) = ext (⇑e) := by
  refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun i => ?_)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Pi.basisFun_apply]
  rw [relabel_ι, ext_ι]
  congr 1
  funext a
  obtain ⟨j, rfl⟩ := e.surjective a
  simp [extLin, e.injective.extend_apply]

/-- **The coefficient of the product of all generators** changes by the sign of the bijection. -/
theorem bijection_top (e : A ≃ B) (x : Grassmann A) :
    coeff Finset.univ (relabel e.symm x) = (-1 : ℂ) ^ reversals e * coeff Finset.univ x := by
  have h := coeff_ext_injective e.toEmbedding Finset.univ x
  rw [Finset.map_univ_equiv] at h
  rw [relabel_symm, reversals, ← Finset.sum_product_right', ← Finset.card_filter]
  exact h

end HTProof.Grassmann
end
