module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A monomial in increasing variables

Layer A of `SPEC.md`: no graph and no field appears here.

`prod_zpow_le_of_partial_sums`: let `0 < τ_0 ≤ τ_1 ≤ … ≤ τ_m = 1` and let `β` be integer
exponents whose partial sums `β_0 + … + β_(l-1)` are at least one for `1 ≤ l ≤ m`. Then
`∏_e τ_e ^ β_e ≤ τ_0`. This is summation by parts: the product is the product of the ratios
`τ_(l-1) / τ_l` to the power of the partial sums.
-/

@[expose] public section

namespace HTProof

/-- A product of integer powers of one nonzero number is the power of the sum. -/
theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {a : ℝ} (ha : a ≠ 0) (g : ι → ℤ) :
    ∏ i ∈ s, a ^ g i = a ^ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

/-- Keep the power of the largest variable. Only proper partial sums are constrained. -/
theorem prod_zpow_le_with_last {m : ℕ} (τ : Fin (m + 1) → ℝ) (hτ : ∀ e, 0 < τ e)
    (hmono : Monotone τ) (β : Fin (m + 1) → ℤ)
    (hA : ∀ l : ℕ, 1 ≤ l → l ≤ m →
      1 ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin (m + 1) => e.val < l), β e) :
    ∏ e, τ e ^ β e ≤ τ 0 * τ (Fin.last m) ^ ((∑ e, β e) - 1) := by
  classical
  have hset : ∀ k : ℕ, ∀ hk : k < m + 1,
      (Finset.univ.filter fun e : Fin (m + 1) => e.val < k + 1)
        = insert (⟨k, hk⟩ : Fin (m + 1)) (Finset.univ.filter fun e : Fin (m + 1) => e.val < k) := by
    intro k hk
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Fin.ext h')
    · rintro (rfl | h)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt h
  have hnot : ∀ k : ℕ, ∀ hk : k < m + 1,
      (⟨k, hk⟩ : Fin (m + 1)) ∉ Finset.univ.filter fun e : Fin (m + 1) => e.val < k := by
    intro k hk h
    simp at h
  have key : ∀ k : ℕ, ∀ hk : k < m + 1,
      ∏ e ∈ Finset.univ.filter (fun e : Fin (m + 1) => e.val < k + 1), τ e ^ β e
        ≤ τ 0 * τ ⟨k, hk⟩
          ^ ((∑ e ∈ Finset.univ.filter (fun e : Fin (m + 1) => e.val < k + 1), β e) - 1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin (m + 1)) = 0 := rfl
      rw [hset 0 hk, Finset.prod_insert (hnot 0 hk), Finset.sum_insert (hnot 0 hk)]
      have hempty : (Finset.univ.filter fun e : Fin (m + 1) => e.val < 0) = ∅ := by
        ext e
        simp
      rw [hempty, Finset.prod_empty, Finset.sum_empty, mul_one, add_zero, h0]
      have h1 : τ 0 * τ 0 ^ (β 0 - 1) = τ 0 ^ β 0 := by
        rw [← zpow_one_add₀ (hτ 0).ne']
        congr 1
        ring
      rw [h1]
    | succ k ih =>
      intro hk
      have hk' : k < m + 1 := Nat.lt_of_succ_lt hk
      have hle : τ ⟨k, hk'⟩ ≤ τ ⟨k + 1, hk⟩ := hmono (Fin.le_def.mpr (Nat.le_succ k))
      have hAk := hA (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (Nat.lt_succ_iff.mp hk)
      obtain ⟨N, hN⟩ : ∃ N : ℕ, (∑ e ∈ Finset.univ.filter
          (fun e : Fin (m + 1) => e.val < k + 1), β e) - 1 = (N : ℤ) :=
        ⟨_, (Int.toNat_of_nonneg (by linarith)).symm⟩
      have hpow : τ ⟨k, hk'⟩ ^ ((∑ e ∈ Finset.univ.filter
            (fun e : Fin (m + 1) => e.val < k + 1), β e) - 1)
          ≤ τ ⟨k + 1, hk⟩ ^ ((∑ e ∈ Finset.univ.filter
            (fun e : Fin (m + 1) => e.val < k + 1), β e) - 1) := by
        rw [hN, zpow_natCast, zpow_natCast]
        exact pow_le_pow_left₀ (hτ _).le hle N
      rw [hset (k + 1) hk, Finset.prod_insert (hnot (k + 1) hk),
        Finset.sum_insert (hnot (k + 1) hk)]
      have hpos : 0 < τ ⟨k + 1, hk⟩ ^ β ⟨k + 1, hk⟩ := zpow_pos (hτ _) _
      calc τ ⟨k + 1, hk⟩ ^ β ⟨k + 1, hk⟩
            * ∏ e ∈ Finset.univ.filter (fun e : Fin (m + 1) => e.val < k + 1), τ e ^ β e
          ≤ τ ⟨k + 1, hk⟩ ^ β ⟨k + 1, hk⟩ * (τ 0 * τ ⟨k, hk'⟩
              ^ ((∑ e ∈ Finset.univ.filter (fun e : Fin (m + 1) => e.val < k + 1), β e) - 1)) :=
            mul_le_mul_of_nonneg_left (ih hk') hpos.le
        _ ≤ τ ⟨k + 1, hk⟩ ^ β ⟨k + 1, hk⟩ * (τ 0 * τ ⟨k + 1, hk⟩
              ^ ((∑ e ∈ Finset.univ.filter (fun e : Fin (m + 1) => e.val < k + 1), β e) - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (hτ 0).le) hpos.le
        _ = τ 0 * τ ⟨k + 1, hk⟩ ^ (β ⟨k + 1, hk⟩
              + ∑ e ∈ Finset.univ.filter (fun e : Fin (m + 1) => e.val < k + 1), β e - 1) := by
            have h2 : β ⟨k + 1, hk⟩
                + ∑ e ∈ Finset.univ.filter (fun e : Fin (m + 1) => e.val < k + 1), β e - 1
                = β ⟨k + 1, hk⟩ + ((∑ e ∈ Finset.univ.filter
                  (fun e : Fin (m + 1) => e.val < k + 1), β e) - 1) := by ring
            rw [h2, zpow_add₀ (hτ _).ne']
            ring
  have hfinal := key m (Nat.lt_succ_self m)
  have hlast' : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  have huniv : (Finset.univ.filter fun e : Fin (m + 1) => e.val < m + 1) = Finset.univ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact e.isLt
  rw [huniv, hlast'] at hfinal
  exact hfinal

/-- **Summation by parts for a monomial.** For `0 < τ_0 ≤ … ≤ τ_m = 1` and integer exponents
whose partial sums over the first `l` variables are at least one for `1 ≤ l ≤ m`, the monomial
is at most `τ_0`. -/
theorem prod_zpow_le_of_partial_sums {m : ℕ} (τ : Fin (m + 1) → ℝ) (hτ : ∀ e, 0 < τ e)
    (hmono : Monotone τ) (hlast : τ (Fin.last m) = 1) (β : Fin (m + 1) → ℤ)
    (hA : ∀ l : ℕ, 1 ≤ l → l ≤ m →
      1 ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin (m + 1) => e.val < l), β e) :
    ∏ e, τ e ^ β e ≤ τ 0 := by
  simpa only [hlast, one_zpow, mul_one] using prod_zpow_le_with_last τ hτ hmono β hA

/-- **Summation by parts for a monomial, on a box.** For `0 < τ_0 ≤ … ≤ τ_m ≤ 1` and integer
exponents whose partial sums over the first `l` variables are at least one for
`1 ≤ l ≤ m + 1`, the monomial is at most `τ_0`. -/
theorem prod_zpow_le_of_partial_sums_le {m : ℕ} (τ : Fin (m + 1) → ℝ) (hτ : ∀ e, 0 < τ e)
    (hmono : Monotone τ) (hlast : τ (Fin.last m) ≤ 1) (β : Fin (m + 1) → ℤ)
    (hA : ∀ l : ℕ, 1 ≤ l → l ≤ m + 1 →
      1 ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin (m + 1) => e.val < l), β e) :
    ∏ e, τ e ^ β e ≤ τ 0 := by
  have h := hA (m + 1) (by omega) le_rfl
  have hall : (Finset.univ.filter fun e : Fin (m + 1) => e.val < m + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun e _ => e.isLt
  rw [hall] at h
  refine (prod_zpow_le_with_last τ hτ hmono β
    (fun l hl hlm => hA l hl (hlm.trans (Nat.le_succ m)))).trans ?_
  exact mul_le_of_le_one_right (hτ 0).le (zpow_le_one₀ (hτ _) hlast (sub_nonneg.mpr h))

end HTProof
