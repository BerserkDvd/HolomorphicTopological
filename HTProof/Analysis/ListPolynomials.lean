module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Products of sums over a list, sorted by the number of the second summands

Layer A of `SPEC.md`: no graph and no field appears here. Let `a x` and `b x` be elements of a
commutative ring for the members `x` of a list `N`. The polynomial `listPolynomial a b N` is the
product of the `a x + b x X`. So its coefficient of `X^c` is the sum of the products with `c`
factors `b x`, and the sum of the coefficients is the product of the `a x + b x`
(`listPolynomial_sum`). Its derivative gives a recursion for the coefficients: `c+1` times the
coefficient of `X^(c+1)` is a sum over the member of the list which gives one of the factors `b x`
(`listPolynomial_succ`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open Polynomial

variable {α A : Type*} [CommRing A] (a b : α → A) (N : List α)

/-- The product of the linear polynomials `a x + b x X` for the members `x` of a list. -/
def listPolynomial : A[X] := (N.map fun x => C (a x) + C (b x) * X).prod

theorem listPolynomial_zero : (listPolynomial a b N).coeff 0 = (N.map a).prod := by
  rw [coeff_zero_eq_eval_zero, listPolynomial, eval_list_prod, List.map_map]
  simp [Function.comp_def]

/-- The degree is at most the length of the list. -/
theorem listPolynomial_degree : (listPolynomial a b N).natDegree ≤ N.length := by
  induction N with
  | nil => simp [listPolynomial]
  | cons x N ih =>
    have h1 : (C (a x) + C (b x) * X).natDegree ≤ 1 := by
      rw [add_comm]
      exact natDegree_linear_le
    exact (natDegree_mul_le.trans (Nat.add_le_add h1 ih)).trans_eq (add_comm _ _)

/-- **The sum of the coefficients** is the product of the sums. -/
theorem listPolynomial_sum {c : ℕ} (hc : N.length ≤ c) :
    ∑ i ∈ Finset.range (c+1), (listPolynomial a b N).coeff i = (N.map fun x => a x + b x).prod := by
  have h1 := eval_eq_sum_range' (n := c+1)
    (Nat.lt_succ_of_le ((listPolynomial_degree a b N).trans hc)) (1 : A)
  simp only [one_pow, mul_one] at h1
  rw [← h1, listPolynomial, eval_list_prod, List.map_map]
  simp [Function.comp_def]

/-- **The recursion for the coefficients.** -/
theorem listPolynomial_succ (c : ℕ) : (listPolynomial a b N).coeff (c+1) * (c+1) =
    ∑ i : Fin N.length, b N[i] * (listPolynomial a b (N.eraseIdx i)).coeff c := by
  have h1 : derivative (listPolynomial a b N) =
      ∑ i : Fin N.length, C (b N[i]) * listPolynomial a b (N.eraseIdx i) := by
    induction N with
    | nil => simp [listPolynomial]
    | cons x N ih =>
      have h2 (N : List α) : listPolynomial a b (x :: N) =
        (C (a x) + C (b x) * X) * listPolynomial a b N := rfl
      rw [h2, derivative_mul, ih, Finset.mul_sum]
      refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
      refine congrArg₂ (· + ·) (congrArg (· * _) (by simp)) (Finset.sum_congr rfl fun i _ => ?_)
      exact (mul_left_comm _ _ _).trans (congrArg (_ * ·) (h2 _).symm)
  rw [← coeff_derivative, h1, finsetSum_coeff]
  simp only [coeff_C_mul]

end HTProof
end
