module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# Finite expansions in the inverse size of a matrix

Layer A. Let `X N` be a sequence with values in a complex vector space, for example a quantity which
depends on the size of matrices.

* `Tends X x` says that `X N = x + ∑ (N+1)^(-k-1) w_k` with finitely many terms, so `x` is the limit
  of `X N` for large `N`. The limit is unique (`Tends.unique`), because a polynomial with infinitely
  many zeros is zero (`coefficients_zero`), and it is compatible with sums, products and linear
  maps.
* **Polynomials in the size** (`eq_sum_choose`). Let `A s` be a sequence such that for all `s > l`
  the alternating sum of `A |S|` over the subsets `S` of a set with `s` elements is zero. Then `A s`
  is a polynomial in `s` of degree at most `l`, by Newton's formula with binomial coefficients. For
  `l' ≥ l` the product of such a polynomial for `s = N + 1` and `(N+1)^(-l')` has a finite expansion
  (`tends_choose`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open scoped Classical

/-- A polynomial with coefficients in a vector space, with a pole of the first order, which vanishes
at `1/(N+1)` for all `N`, has no pole and no coefficients. -/
theorem coefficients_zero {M : Type*} [AddCommGroup M] [Module ℂ M] {u : ℕ → M} {v : M} {B : ℕ}
    (h : ∀ N : ℕ, ∑ k ∈ Finset.range B, ((N : ℂ) + 1)⁻¹ ^ k • u k + ((N : ℂ) + 1) • v = 0) :
    v = 0 ∧ ∀ k < B, u k = 0 := by
  have h1 (φ : M →ₗ[ℂ] ℂ) : φ v = 0 ∧ ∀ k < B, φ (u k) = 0 := by
    let p : Polynomial ℂ := ∑ k ∈ Finset.range B, Polynomial.monomial (k + 1) (φ (u k)) +
      Polynomial.C (φ v)
    have hp : p = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot p (Set.infinite_of_injective_forall_mem
        (f := fun N : ℕ => ((N : ℂ) + 1)⁻¹) (fun N N' hN => ?_) fun N => ?_)
      · have h2 := inv_injective hN
        exact_mod_cast add_right_cancel h2
      · have hN : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast N.succ_ne_zero
        have h2 := congrArg φ (h N)
        rw [map_add, map_sum, map_smul, map_zero, smul_eq_mul] at h2
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_finsetSum]
        have h3 : ∑ k ∈ Finset.range B, Polynomial.eval ((N : ℂ) + 1)⁻¹
            (Polynomial.monomial (k + 1) (φ (u k))) = ((N : ℂ) + 1)⁻¹ *
              ∑ k ∈ Finset.range B, φ (((N : ℂ) + 1)⁻¹ ^ k • u k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.eval_monomial, map_smul, smul_eq_mul, pow_succ]
          ring
        rw [h3, eq_neg_of_add_eq_zero_left h2, mul_neg, ← mul_assoc, inv_mul_cancel₀ hN, one_mul,
          neg_add_cancel]
    have hc (n : ℕ) : p.coeff n = 0 := by rw [hp, Polynomial.coeff_zero]
    simp only [p, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial_apply, Polynomial.coeff_C] at hc
    refine ⟨by simpa using hc 0, fun k hk => ?_⟩
    have h2 := hc (k + 1)
    simpa [hk] using h2
  exact ⟨(Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun φ => (h1 φ).1,
    fun k hk => (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun φ => (h1 φ).2 k hk⟩

/-! ### Limits of finite expansions -/

section Tends

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **A finite expansion** `X N = x + ∑ (N+1)^(-k-1) w_k` in the inverse size, with the limit `x`.
-/
def Tends (X : ℕ → M) (x : M) : Prop := ∃ (B : ℕ) (w : ℕ → M), ∀ N : ℕ,
  X N = x + ∑ k ∈ Finset.range B, ((N : ℂ) + 1)⁻¹ ^ (k + 1) • w k

/-- The limit is unique. -/
theorem Tends.unique {X : ℕ → M} {x x' : M} (h : Tends X x) (h' : Tends X x') : x = x' := by
  obtain ⟨B, w, h⟩ := h
  obtain ⟨B', w', h'⟩ := h'
  let u : ℕ → M := fun k => match k with
    | 0 => x - x'
    | k + 1 => (if k < B then w k else 0) - if k < B' then w' k else 0
  have h1 := (coefficients_zero (u := u) (v := (0 : M)) (B := max B B' + 1) fun N => by
    have h2 := (h N).symm.trans (h' N)
    have h3 (B₁ : ℕ) (hB : B₁ ≤ max B B') (w : ℕ → M) :
        ∑ k ∈ Finset.range B₁, ((N : ℂ) + 1)⁻¹ ^ (k + 1) • w k =
          ∑ k ∈ Finset.range (max B B'),
            ((N : ℂ) + 1)⁻¹ ^ (k + 1) • (if k < B₁ then w k else 0) := by
      refine (Finset.sum_congr rfl fun k hk => ?_).trans
        (Finset.sum_subset (Finset.range_mono hB) fun k _ hk => ?_)
      · rw [ite_eq_left (Finset.mem_range.mp hk)]
      · rw [ite_eq_right (by simpa using hk), smul_zero]
    rw [h3 B (le_max_left _ _), h3 B' (le_max_right _ _)] at h2
    rw [smul_zero, add_zero, Finset.sum_range_succ']
    simp only [u, smul_sub, Finset.sum_sub_distrib, pow_zero, one_smul]
    linear_combination (norm := module) h2).2 0 (Nat.succ_pos _)
  exact sub_eq_zero.mp h1

theorem Tends.congr {X X' : ℕ → M} {x : M} (h : Tends X x) (hX : ∀ N, X' N = X N) : Tends X' x := by
  rwa [show X' = X from funext hX]

theorem tends_const (x : M) : Tends (fun _ => x) x := ⟨0, 0, fun N => by simp⟩

theorem Tends.add {X Y : ℕ → M} {x y : M} (h : Tends X x) (h' : Tends Y y) :
    Tends (fun N => X N + Y N) (x + y) := by
  obtain ⟨B, w, h⟩ := h
  obtain ⟨B', w', h'⟩ := h'
  refine ⟨max B B', fun k => (if k < B then w k else 0) + if k < B' then w' k else 0, fun N => ?_⟩
  have h3 (B₁ : ℕ) (hB : B₁ ≤ max B B') (w : ℕ → M) :
      ∑ k ∈ Finset.range B₁, ((N : ℂ) + 1)⁻¹ ^ (k + 1) • w k =
        ∑ k ∈ Finset.range (max B B'), ((N : ℂ) + 1)⁻¹ ^ (k + 1) • (if k < B₁ then w k else 0) := by
    refine (Finset.sum_congr rfl fun k hk => ?_).trans
      (Finset.sum_subset (Finset.range_mono hB) fun k _ hk => ?_)
    · rw [ite_eq_left (Finset.mem_range.mp hk)]
    · rw [ite_eq_right (by simpa using hk), smul_zero]
  beta_reduce
  rw [h, h', h3 B (le_max_left _ _), h3 B' (le_max_right _ _)]
  simp only [smul_add, Finset.sum_add_distrib]
  abel

theorem Tends.map {M' : Type*} [AddCommGroup M'] [Module ℂ M'] (φ : M →ₗ[ℂ] M') {X : ℕ → M} {x : M}
    (h : Tends X x) : Tends (fun N => φ (X N)) (φ x) := by
  obtain ⟨B, w, h⟩ := h
  exact ⟨B, fun k => φ (w k), fun N => by simp only [h, map_add, map_sum, map_smul]⟩

theorem Tends.smul (c : ℂ) {X : ℕ → M} {x : M} (h : Tends X x) : Tends (fun N => c • X N) (c • x) :=
  h.map (c • LinearMap.id)

theorem Tends.sum {β : Type*} (s : Finset β) {X : β → ℕ → M} {x : β → M}
    (h : ∀ b ∈ s, Tends (X b) (x b)) : Tends (fun N => ∑ b ∈ s, X b N) (∑ b ∈ s, x b) := by
  induction s using Finset.induction_on with
  | empty => simpa using tends_const (0 : M)
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b s)).add
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

/-- A sequence with a limit, divided by the size. -/
theorem Tends.div {X : ℕ → M} {x : M} (h : Tends X x) :
    Tends (fun N => ((N : ℂ) + 1)⁻¹ • X N) 0 := by
  obtain ⟨B, w, h⟩ := h
  refine ⟨B + 1, fun k => match k with | 0 => x | k + 1 => w k, fun N => ?_⟩
  beta_reduce
  rw [h, Finset.sum_range_succ', zero_add, smul_add, add_comm, Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, ← pow_succ']
  · simp

theorem Tends.pow_div {X : ℕ → M} {x : M} (h : Tends X x) (k : ℕ) :
    Tends (fun N => ((N : ℂ) + 1)⁻¹ ^ (k + 1) • X N) 0 := by
  induction k with
  | zero => exact h.div.congr fun N => by rw [zero_add, pow_one]
  | succ k ih => exact ih.div.congr fun N => by rw [smul_smul, ← pow_succ']

/-- The limit of a product. -/
theorem Tends.mul {B : Type*} [Ring B] [Algebra ℂ B] {X Y : ℕ → B} {x y : B} (h : Tends X x)
    (h' : Tends Y y) : Tends (fun N => X N * Y N) (x * y) := by
  obtain ⟨K, w, h⟩ := h
  have h1 := (h'.map (LinearMap.mulLeft ℂ x)).add (Tends.sum (Finset.range K) fun k _ =>
    (h'.map (LinearMap.mulLeft ℂ (w k))).pow_div k)
  rw [Finset.sum_const_zero, add_zero] at h1
  refine h1.congr fun N => ?_
  rw [h, add_mul, Finset.sum_mul]
  simp only [LinearMap.mulLeft_apply, smul_mul_assoc]

/-- **The weight of a graph** with `s` closed lines at the order `ħ^l`, for `ħ = g/(N+1)`. -/
theorem tends_weight (g : ℂ) {s l e : ℕ} (h : s ≤ l + e) (x : M) :
    Tends (fun N : ℕ => (((N : ℂ) + 1) ^ e)⁻¹ • ((g * ((N : ℂ) + 1)⁻¹) ^ l * ((N : ℂ) + 1) ^ s) • x)
      (if s = l + e then g ^ l • x else 0) := by
  have hN (N : ℕ) : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast N.succ_ne_zero
  have h1 (N : ℕ) : (((N : ℂ) + 1) ^ e)⁻¹ • ((g * ((N : ℂ) + 1)⁻¹) ^ l * ((N : ℂ) + 1) ^ s) • x =
      ((N : ℂ) + 1)⁻¹ ^ (l + e - s) • g ^ l • x := by
    rw [smul_smul, smul_smul]
    congr 1
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
    rw [hm, Nat.add_sub_cancel_left, mul_pow]
    have h2 : ((N : ℂ) + 1) ^ l * ((N : ℂ) + 1) ^ e = ((N : ℂ) + 1) ^ s * ((N : ℂ) + 1) ^ m := by
      rw [← pow_add, ← pow_add, hm]
    have h3 := pow_ne_zero l (hN N)
    have h4 := pow_ne_zero e (hN N)
    have h5 := pow_ne_zero m (hN N)
    rw [inv_pow, inv_pow]
    field_simp
    linear_combination -(g ^ l) * h2
  refine Tends.congr ?_ h1
  split
  · rename_i hs
    exact Tends.congr (tends_const _) fun N => by
      rw [hs, Nat.sub_self, pow_zero, one_smul]
  · refine ⟨l + e - s, fun k => if k + 1 = l + e - s then g ^ l • x else 0, fun N => ?_⟩
    rw [zero_add, Finset.sum_eq_single (l + e - s - 1)]
    · beta_reduce
      rw [show l + e - s - 1 + 1 = l + e - s by omega, ite_eq_left rfl]
    · intro k _ hk
      beta_reduce
      rw [ite_eq_right (by omega), smul_zero]
    · exact fun h2 => absurd (Finset.mem_range.mpr (by omega)) h2

end Tends

/-! ### Polynomials in the size -/

section Newton

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The alternating sum of the first `k + 1` values of a sequence, with binomial coefficients: the
difference of the order `k` at zero. -/
def alternatingSum (A : ℕ → M) (k : ℕ) : M :=
  ∑ i ∈ Finset.range (k + 1), ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) • A i

/-- The alternating sum over the subsets of a set with `s` elements. -/
theorem sum_subsets (A : ℕ → M) (s : ℕ) :
    ∑ S : Finset (Fin s), (-1 : ℂ) ^ Sᶜ.card • A S.card = alternatingSum A s := by
  have h1 := Finset.sum_powerset_apply_card (fun i => (-1 : ℂ) ^ (s - i) • A i)
    (x := (Finset.univ : Finset (Fin s)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h1
  refine (Finset.sum_congr rfl fun S _ => ?_).trans (h1.trans (Finset.sum_congr rfl fun i _ => ?_))
  · rw [Finset.card_compl, Fintype.card_fin]
  · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]

/-- The alternating sum is an iterated difference. -/
theorem fwdDiff_iter_zero (A : ℕ → M) (k : ℕ) : (fwdDiff 1)^[k] A 0 = alternatingSum A k := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zero_add, smul_eq_mul, mul_one, ← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  rfl

/-- **Newton's formula.** If the alternating sums over all subsets of a set with `s` elements are
zero for `s > l`, then `A s` is a polynomial in `s` of degree at most `l`. -/
theorem eq_sum_choose {A : ℕ → M} {l : ℕ} (h : ∀ s, l < s → alternatingSum A s = 0) (s : ℕ) :
    A s = ∑ k ∈ Finset.range (l + 1), (s.choose k : ℂ) • alternatingSum A k := by
  have h1 := shift_eq_sum_fwdDiff_iter 1 A s 0
  rw [zero_add, smul_eq_mul, mul_one] at h1
  -- both sums are equal to the sum over the numbers up to `s + l`
  have h2 (n : ℕ) (hn : ∀ k, n ≤ k → (s.choose k : ℂ) • alternatingSum A k = 0)
      (hn' : n ≤ s + l + 1) : ∑ k ∈ Finset.range n, (s.choose k : ℂ) • alternatingSum A k =
        ∑ k ∈ Finset.range (s + l + 1), (s.choose k : ℂ) • alternatingSum A k :=
    Finset.sum_subset (Finset.range_mono hn') fun k _ hk =>
      hn k (not_lt.mp (mt Finset.mem_range.mpr hk))
  rw [h1, h2 (l + 1) (fun k hk => by rw [h k hk, smul_zero]) (by omega),
    ← h2 (s + 1) (fun k hk => by rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_smul])
      (by omega)]
  exact Finset.sum_congr rfl fun k _ => by rw [fwdDiff_iter_zero, Nat.cast_smul_eq_nsmul]

/-- **The weight of a graph.** The number of the choices of `k` elements of a set with `N + 1`
elements, divided by `(N+1)^(l+j)`, has a finite expansion if `k ≤ l`. The limit is zero unless
`k = l` and `j = 0`. -/
theorem tends_choose {k l : ℕ} (h : k ≤ l) (j : ℕ) (x : M) :
    Tends (fun N : ℕ => (((N + 1).choose k : ℂ) * ((N : ℂ) + 1)⁻¹ ^ (l + j)) • x)
      (if k = l ∧ j = 0 then (k.factorial : ℂ)⁻¹ • x else 0) := by
  -- the binomial coefficient as a polynomial
  let p : Polynomial ℂ := descPochhammer ℂ k
  have hp : p.natDegree = k := descPochhammer_natDegree ℂ k
  have h1 (N : ℕ) : ((N + 1).choose k : ℂ) =
      ∑ i ∈ Finset.range (k + 1), ((k.factorial : ℂ)⁻¹ * p.coeff i) * ((N : ℂ) + 1) ^ i := by
    rw [Nat.cast_choose_eq_descPochhammer_div, Polynomial.eval_eq_sum_range, hp, div_eq_inv_mul,
      Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have h2 := Tends.sum (Finset.range (k + 1)) fun i hi => (tends_weight 1 (s := i) (l := l + j)
    (e := 0) (by have := Finset.mem_range.mp hi; omega) x).smul ((k.factorial : ℂ)⁻¹ * p.coeff i)
  have h3 : ∑ i ∈ Finset.range (k + 1), ((k.factorial : ℂ)⁻¹ * p.coeff i) •
      (if i = l + j + 0 then (1 : ℂ) ^ (l + j) • x else 0) =
        if k = l ∧ j = 0 then (k.factorial : ℂ)⁻¹ • x else 0 := by
    split
    · next h4 =>
      obtain ⟨rfl, rfl⟩ := h4
      simp only [add_zero, one_pow, one_smul]
      rw [Finset.sum_eq_single_of_mem k (Finset.self_mem_range_succ k) fun i _ hi => by
        rw [ite_eq_right hi, smul_zero], ite_eq_left rfl]
      have h5 : p.coeff k = 1 := by
        have h6 := monic_descPochhammer ℂ k
        rwa [Polynomial.Monic, Polynomial.leadingCoeff, descPochhammer_natDegree] at h6
      rw [h5, mul_one]
    · next h4 =>
      refine Finset.sum_eq_zero fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [ite_eq_right (by omega), smul_zero]
  rw [h3] at h2
  refine h2.congr fun N => ?_
  rw [h1, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_zero, inv_one, one_smul, one_mul, smul_smul]
  congr 1
  ring

end Newton

end HTProof
end
