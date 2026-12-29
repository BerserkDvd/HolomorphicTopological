module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Linear maps on polynomials which are given on the monomials

Layer A of `SPEC.md`: no graph and no field appears here. `onMonomials F` is the linear map on
polynomials with complex coefficients with the value `F d` on the monomial with the exponents `d`.
For a product of polynomials in different variables it can be computed one factor after the other
(`onMonomials_mul`). The variables of a monomial can be listed (`monomialWord`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open MvPolynomial
open scoped Classical

variable {α β γ M : Type} [AddCommGroup M] [Module ℂ M]

/-- The linear map on polynomials with the value `F d` on the monomial with the exponents `d`. -/
def onMonomials (F : (α →₀ ℕ) → M) : MvPolynomial α ℂ →ₗ[ℂ] M := (basisMonomials α ℂ).constr ℂ F

theorem onMonomials_monomial (F : (α →₀ ℕ) → M) (d : α →₀ ℕ) (c : ℂ) :
    onMonomials F (monomial d c) = c • F d := by
  have h1 := (basisMonomials α ℂ).constr_basis ℂ F d
  rw [coe_basisMonomials] at h1
  rw [onMonomials, ← h1, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem onMonomials_eq (F : (α →₀ ℕ) → M) (P : MvPolynomial α ℂ) :
    onMonomials F P = ∑ d ∈ P.support, P.coeff d • F d := by
  conv_lhs => rw [P.as_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ => onMonomials_monomial F d _

/-- A product of polynomials in different variables. -/
theorem onMonomials_mul (F : (γ →₀ ℕ) → M) (i : α → γ) (j : β → γ) (Q : MvPolynomial α ℂ)
    (P : MvPolynomial β ℂ) : onMonomials F (rename i Q * rename j P) =
      onMonomials (fun q => onMonomials (fun d => F (q.mapDomain i + d.mapDomain j)) P) Q := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => rw [map_add, add_mul, map_add, h, h', map_add]
  | monomial q c =>
    rw [onMonomials_monomial]
    induction P using MvPolynomial.induction_on' with
    | add P P' h h' => rw [map_add, mul_add, map_add, h, h', map_add, smul_add]
    | monomial d c' => rw [rename_monomial, rename_monomial, monomial_mul_monomial,
        onMonomials_monomial, onMonomials_monomial, mul_smul]

/-- The list of the variables of a monomial. -/
def monomialWord (d : α →₀ ℕ) : List α := (Finsupp.toMultiset d).toList

theorem monomialWord_eq_nil {d : α →₀ ℕ} : monomialWord d = [] ↔ d = 0 := by
  rw [monomialWord, Multiset.toList_eq_nil, Finsupp.toMultiset_eq_iff, map_zero]

theorem monomialWord_add (d d' : α →₀ ℕ) :
    (monomialWord (d + d')).Perm (monomialWord d ++ monomialWord d') := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add]
  simp only [monomialWord, Multiset.coe_toList, map_add]

theorem monomialWord_map (f : α → β) (d : α →₀ ℕ) :
    (monomialWord (d.mapDomain f)).Perm ((monomialWord d).map f) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.map_coe]
  simp only [monomialWord, Multiset.coe_toList, Finsupp.toMultiset_map]

/-- A product over the list of the variables. -/
theorem monomialWord_prod {C : Type*} [CommMonoid C] (f : α → C) (d : α →₀ ℕ) :
    ((monomialWord d).map f).prod = d.prod fun a k => f a ^ k := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, monomialWord, Multiset.coe_toList,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]

theorem onMonomials_mul_left (c : ℂ) (F : (α →₀ ℕ) → ℂ) (P : MvPolynomial α ℂ) :
    onMonomials (fun q => c * F q) P = c * onMonomials F P := by
  simp only [onMonomials_eq, smul_eq_mul, Finset.mul_sum, mul_left_comm c]

end HTProof
end
