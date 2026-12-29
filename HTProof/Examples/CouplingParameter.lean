module

public import HTProof.Analysis.TruncatedPolynomials
public import HTProof.Examples.Consistency

/-!
# The parameters `ℂ[r]/(r^N)`

Layer D, for examples of statement D6 of `SPEC.md`, section 5. For the couplings `F ⊗ r` of one
density `F` one can use the algebra `ℂ[r]/(r^N)` with the ideal `(r)`. The loop parameter is a
complex number `ħ` (`Parameters.oneParameter`).

* `parameter_pow`, `parameter_ne_zero`: `r^N = 0`, and `r^k` is not zero for `k < N`.
* `oneParameter_complex`: every element is the sum of a complex number and an element of the ideal.
* `mem_ideal_pow`: the elements of `(r^k)` are the linear combinations of `r^k, …, r^(N-1)`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

namespace Parameters

open Polynomial

/-- The parameter `r` of the algebra `ℂ[r]/(r^N)`. -/
def parameter (N : ℕ) : Truncation N := Ideal.Quotient.mk _ X

/-- The power `r^N` is zero. -/
theorem parameter_pow (N : ℕ) : parameter N ^ N = 0 := by
  rw [parameter, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- The powers `r^k` with `k < N` are not zero. -/
theorem parameter_ne_zero {N k : ℕ} (h : k < N) : parameter N ^ k ≠ 0 := by
  rw [parameter, ← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    X_pow_dvd_iff]
  exact fun h' => one_ne_zero ((coeff_X_pow_self k).symm.trans (h' k h))

/-- The parameter algebra `ℂ[r]/(r^N)` with the ideal `(r)`. The loop parameter is the complex
number `ħ`. -/
def oneParameter (N : ℕ) (ħ : ℂ) : Parameters (Truncation N) :=
  commutative (Ideal.span {parameter N}) N
    (by rw [Ideal.span_singleton_pow, parameter_pow, Ideal.span_singleton_eq_bot])
    (algebraMap ℂ _ ħ)

/-- The parameter `r` is in the ideal `(r)`. -/
theorem parameter_mem (N : ℕ) (ħ : ℂ) : parameter N ∈ (oneParameter N ħ).ideal :=
  Ideal.mem_span_singleton_self _

/-- Every element is the sum of a complex number and an element of the ideal. -/
theorem oneParameter_complex {N : ℕ} {ħ : ℂ} (x : Truncation N) :
    ∃ c : ℂ, x - algebraMap ℂ _ c ∈ (oneParameter N ħ).ideal := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨p, hp⟩ := X_dvd_sub_C (p := q)
  refine ⟨q.coeff 0, Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk _ p, ?_⟩⟩
  exact ((map_sub (Ideal.Quotient.mk _) q (C (q.coeff 0))).symm.trans (congrArg _ hp)).trans
    (map_mul _ _ _)

/-- The elements of the ideal `(r^k)` are the linear combinations of `r^k, …, r^(N-1)`. -/
theorem mem_ideal_pow {N : ℕ} {ħ : ℂ} {k : ℕ} {x : Truncation N}
    (hx : x ∈ (oneParameter N ħ).ideal ^ k) :
    ∃ c : Fin (N - k) → ℂ, x = ∑ j, c j • parameter N ^ (k + j.val) := by
  change x ∈ Ideal.span {parameter N} ^ k at hx
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨fun j => q.coeff j.val, ?_⟩
  have h1 (i : ℕ) : Ideal.Quotient.mk _ (monomial i (q.coeff i)) * parameter N ^ k =
      q.coeff i • parameter N ^ (k + i) := by
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_assoc, add_comm k, pow_add]
    exact (Algebra.smul_def (q.coeff i) (parameter N ^ i * parameter N ^ k)).symm
  rw [Fin.sum_univ_eq_sum_range fun j => q.coeff j • parameter N ^ (k + j)]
  conv_lhs => rw [q.as_sum_range' (max (q.natDegree + 1) (N - k))
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
  rw [map_sum, Finset.sum_mul]
  simp only [h1]
  refine (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi => ?_).symm
  have h2 : N ≤ k + i := by
    rw [Finset.mem_range] at hi
    omega
  rw [pow_eq_zero_of_le h2 (parameter_pow N), smul_zero]

end Parameters

end HTProof.Pairing
end
