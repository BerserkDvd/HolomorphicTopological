module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Coefficients of polynomials, and powers of ideals

Layer A of `SPEC.md`: no graph and no field appears here. Only the first statement needs a
commutative ring.

* `map_prod_mul_sum_pow`: the `k`-th power of the sum of `k` elements whose squares are zero is `k!`
  times their product. So the coefficient of `ζ ^ k` of a polynomial in `ζ` can be read off from its
  value at such a sum.
* `tensor_polynomial_eq_zero`: a tensor with coefficients in the polynomials is zero if all its
  coefficients are zero.
* `polynomial_coeff_mem_pow`: if an ideal is nilpotent, so is the ideal of the polynomials with
  coefficients in it.
* `prod_mem_pow_sum`: a product lies in the power of a two-sided ideal which is given by the number
  of its factors in the ideal.
-/

@[expose] public section

namespace HTProof

open TensorProduct Polynomial

/-- **The powers of a sum of elements whose squares are zero.** Let `a` be the sum of the elements
`e i` of a commutative ring for `i` in the finite set `T`, where the squares of all `e i` are zero.
Let `l` be an additive map which has the value `r` at the product of all `e i`, and the value zero
at the products over the smaller subsets of `T`. If the subset `S` of `T` has `j` elements less than
`T`, then `l` has the value `j! r` at `(∏ i ∈ S, e i) * a ^ j`, and otherwise it has the value
zero. -/
theorem map_prod_mul_sum_pow {ι A M F : Type*} [DecidableEq ι] [CommSemiring A] [AddCommMonoid M]
    [FunLike F A M] [AddMonoidHomClass F A M] (l : F) {e : ι → A} (he : ∀ i, e i * e i = 0)
    {T : Finset ι} {r : M} (hl : ∀ S ⊆ T, l (∏ i ∈ S, e i) = if S = T then r else 0) (j : ℕ) :
    ∀ S ⊆ T, l ((∏ i ∈ S, e i) * (∑ i ∈ T, e i) ^ j) =
      if S.card + j = T.card then j.factorial • r else 0 := by
  induction j with
  | zero =>
    intro S hS
    rw [pow_zero, mul_one, hl S hS, Nat.factorial_zero, one_smul, add_zero]
    exact if_congr ⟨congrArg _, fun h => Finset.eq_of_subset_of_card_le hS h.ge⟩ rfl rfl
  | succ j ih =>
    intro S hS
    have h1 : ∀ i ∈ S, (∏ m ∈ S, e m) * (e i * (∑ m ∈ T, e m) ^ j) = 0 := fun i hi => by
      rw [← Finset.mul_prod_erase _ _ hi, mul_mul_mul_comm, he, zero_mul]
    have h2 : ∀ i ∈ T \ S, l ((∏ m ∈ S, e m) * (e i * (∑ m ∈ T, e m) ^ j)) =
        if S.card + (j+1) = T.card then j.factorial • r else 0 := fun i hi => by
      obtain ⟨hT, hi⟩ := Finset.mem_sdiff.mp hi
      rw [← mul_assoc, mul_comm _ (e i), ← Finset.prod_insert hi,
        ih _ (Finset.insert_subset hT hS), Finset.card_insert_of_notMem hi, add_right_comm]
      rfl
    rw [pow_succ', Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sdiff hS, Finset.sum_eq_zero h1,
      add_zero, map_sum, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_sdiff_of_subset hS]
    split_ifs with h
    · rw [smul_smul, ← h, Nat.add_sub_cancel_left, Nat.factorial_succ]
    · exact smul_zero _

/-- A tensor with coefficients in the polynomials is zero if all its coefficients are zero. -/
theorem tensor_polynomial_eq_zero {k M A : Type*} [CommSemiring k] [AddCommMonoid M] [Module k M]
    [Semiring A] [Algebra k A] {y : M ⊗[k] A[X]}
    (h : ∀ n, ((lcoeff A n).restrictScalars k).lTensor M y = 0) : y = 0 := by
  let e : A[X] ≃ₗ[k] (ℕ →₀ A) := AddMonoidAlgebra.coeffLinearEquiv k
  refine ((e.lTensor M).trans (finsuppRight k k M A ℕ)).map_eq_zero_iff.mp (Finsupp.ext fun n => ?_)
  exact (finsuppRight_apply _ n).trans ((LinearMap.lTensor_comp_apply ..).symm.trans (h n))

/-- If all polynomials in the left ideal `J` have coefficients in the left ideal `I`, then all
polynomials in `J ^ m` have coefficients in `I ^ m`. -/
theorem polynomial_coeff_mem_pow {A : Type*} [Semiring A] {I : Ideal A} {J : Ideal A[X]}
    (h : ∀ f ∈ J, ∀ n, f.coeff n ∈ I) (m : ℕ) : ∀ f ∈ J ^ m, ∀ n, f.coeff n ∈ I ^ m := by
  induction m with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ m ih =>
    rw [Submodule.pow_succ, Submodule.pow_succ]
    refine fun f hf => Submodule.mul_induction_on hf (fun a ha b hb n => ?_) fun a b ha hb n => ?_
    · rw [coeff_mul]
      exact sum_mem fun i _ => Ideal.mul_mem_mul (ih a ha _) (h b hb _)
    · rw [coeff_add]
      exact add_mem (ha n) (hb n)

open scoped Classical in
/-- **A product with some factors in an ideal** lies in the power of the two-sided ideal which is
given by the number of these factors. -/
theorem prod_mem_pow_sum {α A : Type*} [Semiring A] (I : Ideal A) [I.IsTwoSided] (r : α → A)
    (l : List α) : (l.map r).prod ∈ I ^ (l.map fun i => if r i ∈ I then 1 else 0).sum := by
  induction l using List.reverseRecOn with
  | nil => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | append_singleton l i ih =>
    simp only [List.map_append, List.prod_append, List.sum_append, List.map_singleton,
      List.prod_singleton, List.sum_singleton]
    split
    · rw [Submodule.pow_succ]
      exact Ideal.mul_mem_mul ih ‹_›
    · exact Ideal.mul_mem_right _ _ ih

end HTProof
