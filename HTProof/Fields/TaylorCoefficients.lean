module

public import HTProof.Fields.OperatorDerivations
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Pi.Interval

/-!
# Taylor coefficients of operators

Layer F of `SPEC.md`, sections 4.1 and 4.3. For a multi-index `n` let `taylor n x = ∂^n x / n!` be
the Taylor coefficient of the operator `x`. These coefficients are used for matrices of ghosts with
derivatives, in statement D9.

* `taylor_mul`: **the Leibniz rule**, `(x y)_n = ∑_(k + l = n) x_k y_l`.
* `derivative_taylor`: `∂_a x_n = (n_a + 1) x_(n + e_a)`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open scoped Classical

section Taylor

variable {ι : Type} {odd : ι → Bool} {H : ℕ}

/-- The Taylor coefficient `∂^n x / n!` of an operator, for a multi-index `n`. -/
def taylor (n : Fin H → ℕ) : Alg odd H →ₗ[ℂ] Alg odd H :=
  (∏ a, ((n a).factorial : ℂ))⁻¹ • iterD odd n

theorem factorials_ne (n : Fin H → ℕ) : (∏ a, ((n a).factorial : ℂ))⁻¹ ≠ 0 :=
  inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => Nat.cast_ne_zero.mpr (n a).factorial_ne_zero)

theorem taylor_zero (x : Alg odd H) : taylor 0 x = x := by
  simp [taylor, iterD_zero]

theorem taylor_single (a : Fin H) (x : Alg odd H) :
    taylor (Pi.single a 1) x = (derivatives odd H).D a x := by
  have h (c : Fin H) : (Pi.single a 1 : Fin H → ℕ) c ≤ 1 := by
    by_cases hc : c = a
    · rw [hc, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hc]
      exact zero_le_one
  have h1 : ∏ c, (((Pi.single a 1 : Fin H → ℕ) c).factorial : ℂ) = 1 :=
    Finset.prod_eq_one fun c _ => by rw [Nat.factorial_eq_one.mpr (h c), Nat.cast_one]
  rw [taylor, LinearMap.smul_apply, h1, inv_one, one_smul, iterD_single]

theorem taylor_jet (n : Fin H → ℕ) (i : ι) :
    taylor n (jet odd i 0) = (∏ a, ((n a).factorial : ℂ))⁻¹ • jet odd i n := by
  rw [taylor, LinearMap.smul_apply, iterD_jet, zero_add]

theorem derivative_taylor (a : Fin H) (n : Fin H → ℕ) (x : Alg odd H) :
    (derivatives odd H).D a (taylor n x) = ((n a : ℂ) + 1) • taylor (n + Pi.single a 1) x := by
  have h : ∏ c, (((n + Pi.single a 1 : Fin H → ℕ) c).factorial : ℂ) =
      (n a + 1) * ∏ c, ((n c).factorial : ℂ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase Finset.univ (fun c => ((n c).factorial : ℂ)) (Finset.mem_univ a),
      ← mul_assoc]
    congr 1
    · simp [Nat.factorial_succ]
    · refine Finset.prod_congr rfl fun c hc => ?_
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hc)]
  have h1 : (n a : ℂ) + 1 ≠ 0 := by exact_mod_cast (n a).succ_ne_zero
  rw [taylor, taylor, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, iterD_step, smul_smul,
    h, mul_inv, mul_inv_cancel_left₀ h1]

/-- The multi-indices up to a unit vector. -/
theorem le_single {z : Fin H} {n : Fin H → ℕ} :
    n ≤ Pi.single z 1 ↔ n = 0 ∨ n = Pi.single z 1 := by
  constructor
  · intro h
    have h1 (c : Fin H) (hc : c ≠ z) : n c = 0 := by simpa [hc] using h c
    have h2 : n z ≤ 1 := by simpa using h z
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h3 | h3
    · refine .inl (funext fun c => ?_)
      by_cases hc : c = z
      · rw [hc, h3, Pi.zero_apply]
      · exact h1 c hc
    · refine .inr (funext fun c => ?_)
      by_cases hc : c = z
      · rw [hc, h3, Pi.single_eq_same]
      · rw [h1 c hc, Pi.single_eq_of_ne hc]
  · rintro (rfl | rfl)
    · exact fun _ => Nat.zero_le _
    · exact le_rfl

/-- A sum over the multi-indices up to `m` can be shifted in the direction `a`, if the terms vanish
for `k a = 0` and outside the range. -/
theorem sum_shift {M : Type*} [AddCommMonoid M] {m : Fin H → ℕ} (a : Fin H)
    {φ : (Fin H → ℕ) → M} (h : ∀ k, φ k ≠ 0 → 1 ≤ k a ∧ k ≤ m) :
    ∑ k ∈ Finset.Iic m, φ (k + Pi.single a 1) = ∑ k ∈ Finset.Iic m, φ k := by
  refine Finset.sum_bij_ne_zero (fun k _ _ => k + Pi.single a 1) ?_ ?_ ?_ fun _ _ _ => rfl
  · exact fun k _ hk => Finset.mem_Iic.mpr (h _ hk).2
  · exact fun k _ _ l _ _ hkl => add_right_cancel hkl
  · intro k hk h0
    have h1 : k - Pi.single a 1 + Pi.single a 1 = k := by
      funext c
      have h2 := (h k h0).1
      by_cases hc : c = a
      · subst hc
        simp [Nat.sub_add_cancel h2]
      · simp [hc]
    exact ⟨k - Pi.single a 1, Finset.mem_Iic.mpr fun c =>
      (Nat.sub_le _ _).trans (Finset.mem_Iic.mp hk c), by rwa [h1], h1⟩

/-- **The Leibniz rule for Taylor coefficients**, `(x y)_n = ∑_(k+l=n) x_k y_l`. -/
theorem taylor_mul (x y : Alg odd H) (n : Fin H → ℕ) {m : Fin H → ℕ} (hn : n ≤ m) :
    taylor n (x * y) = ∑ k ∈ Finset.Iic m, ∑ l ∈ Finset.Iic m,
      if k + l = n then taylor k x * taylor l y else 0 := by
  induction n using orders_induction with
  | zero =>
    have h (k l : Fin H → ℕ) : k + l = 0 ↔ k = 0 ∧ l = 0 := by
      simp [_root_.funext_iff]
    simp [h, ite_and, taylor_zero]
  | step n a ih =>
    have hn' : n ≤ m := le_self_add.trans hn
    have h0 : (n a : ℂ) + 1 ≠ 0 := by exact_mod_cast (n a).succ_ne_zero
    refine smul_right_injective _ h0 ?_
    change _ • _ = _ • _
    rw [← derivative_taylor, ih hn', map_sum]
    let φ (k l : Fin H → ℕ) : Alg odd H :=
      if k + l = n + Pi.single a 1 then (k a : ℂ) • (taylor k x * taylor l y) else 0
    let ψ (k l : Fin H → ℕ) : Alg odd H :=
      if k + l = n + Pi.single a 1 then (l a : ℂ) • (taylor k x * taylor l y) else 0
    have h1 (k l : Fin H → ℕ) : (derivatives odd H).D a
        (if k + l = n then taylor k x * taylor l y else 0) =
        φ (k + Pi.single a 1) l + ψ k (l + Pi.single a 1) := by
      have h2 : k + Pi.single a 1 + l = n + Pi.single a 1 ↔ k + l = n := by
        rw [add_right_comm, add_left_inj]
      have h3 : k + (l + Pi.single a 1) = n + Pi.single a 1 ↔ k + l = n := by
        rw [← add_assoc, add_left_inj]
      simp only [φ, ψ, h2, h3]
      split_ifs
      · rw [Derivatives.leibniz, derivative_taylor, derivative_taylor]
        simp
      · rw [map_zero, add_zero]
    have h2 (l : Fin H → ℕ) := sum_shift (m := m) a (φ := fun k => φ k l) fun k hk => by
      by_cases h4 : k + l = n + Pi.single a 1
      · refine ⟨?_, le_self_add.trans (h4.trans_le hn)⟩
        by_contra h5
        exact hk (by simp [φ, show k a = 0 by omega])
      · exact absurd (ite_eq_right h4) hk
    have h3 (k : Fin H → ℕ) := sum_shift (m := m) a (φ := ψ k) fun l hl => by
      by_cases h4 : k + l = n + Pi.single a 1
      · refine ⟨?_, le_add_self.trans (h4.trans_le hn)⟩
        by_contra h5
        exact hl (by simp [ψ, show l a = 0 by omega])
      · exact absurd (ite_eq_right h4) hl
    simp only [map_sum, h1, Finset.sum_add_distrib, h3]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_comm,
      ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [φ, ψ]
    split_ifs with h4
    · rw [← add_smul]
      congr 1
      have h5 := congrFun h4 a
      simp only [Pi.add_apply, Pi.single_eq_same] at h5
      exact_mod_cast h5
    · rw [add_zero, smul_zero]

end Taylor

end HTProof.Pairing.Operator
end
