module

public import HTProof.Fields.IteratedBracket
public import HTProof.Fields.JetWord

/-!
# Separating the jet variables of one output

Layers F and D, statements F2 and D1. Expand a jet polynomial
in its monomials. Each monomial is the tensor of one polynomial
per surviving letter. The same expansion can be used before
taking a class, after realization or inside a linear insertion.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial
open scoped Classical

variable {l H : ℕ}

def separate (p : Fin l × Fin H →₀ ℕ) (i : Fin l) : MvPolynomial (Fin H) ℂ :=
  ∏ a, X a ^ p (i,a)

theorem tensor_separate (p : Fin l × Fin H →₀ ℕ) :
    tensorJets (separate p) = monomial p (1 : ℂ) := by
  have hp : tensorJets (separate p) = ∏ x, (X x : Jets (Fin l) H) ^ p x := by
    rw [Fintype.prod_prod_type]
    simp only [tensorJets,separate,map_prod,map_pow,rename_X]
  rw [hp,← prod_X_pow_eq_monomial]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.mp hi,pow_zero]

theorem separate_sum (P : Jets (Fin l) H) :
    ∑ p : P.support, P.coeff p.val • tensorJets (separate p.val) = P := by
  conv_rhs => rw [P.as_sum]
  rw [← Finset.sum_coe_sort P.support]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [tensor_separate,← map_smul,smul_eq_mul,mul_one]

theorem separate_linear {M : Type} [AddCommGroup M] [Module ℂ M] (P : Jets (Fin l) H)
    (F : Jets (Fin l) H →ₗ[ℂ] M) :
    ∑ p : P.support, P.coeff p.val • F (tensorJets (separate p.val)) = F P := by
  simpa only [map_sum,map_smul] using congrArg F (separate_sum P)

end HTProof.Pairing
end
