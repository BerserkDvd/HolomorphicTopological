module

public import HTProof.Fields.OddExtension

/-!
# Counting the factors with an odd parameter

Layer F, for statement D1 of `SPEC.md`. Some of the coefficients in an ordered product of words are
multiplied by the odd parameter `θ` from the left, past the fields of their word (`raised`). The
product is `y θ^m`, where `m` is the number of these factors (`raised_collect`). So the coefficient
of `θ` is zero unless there is exactly one of them (`rightCoeff_power`). If the coefficients are in
an ideal `I`, and those with `θ` in `I²`, then `y` is in the power of `I` with the exponent `n + m`
for `n` factors.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.OddExtension

open Koszul
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ} (τ : R →ₐ[ℂ] R)

/-- The coefficient `x` of a word with fields of the parity `p`, multiplied by `θ` from the left
past the fields if `b` is true. -/
def raised (p : ℕ) (b : Bool) (x : R) : Mat R :=
  if b then (-1 : ℂ)^p • (theta R * includeBase τ x) else includeBase τ x

variable (f t : Fin n → ℕ) (b : Fin n → Bool) (r : Fin n → R)

theorem map_ideal_power {I : Ideal R} (hτ : ∀ x ∈ I, τ x ∈ I) (m : ℕ) :
    ∀ x ∈ I^m, τ x ∈ I^m := by
  induction m with
  | zero => simp [Submodule.pow_zero,Ideal.one_eq_top]
  | succ m ih =>
    rw [Submodule.pow_succ]
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro u hu v hv
      rw [map_mul]
      exact Ideal.mul_mem_mul (ih u hu) (hτ v hv)
    · intro u v hu hv
      rw [map_add]
      exact add_mem hu hv

/-- Each marked input carries one extra power of I when the
direction has coefficients in I². -/
def filtered (k : ℕ) (y : R) : Prop :=
  ∀ I : Ideal R, (∀ x ∈ I, τ x ∈ I) → (∀ i, r i ∈ I^(1+(b i).toNat)) → y ∈ I^k

theorem raised_product (L : List (Fin n)) :
    ∃ y, (L.map fun i => raised τ (f i) (b i) (r i)).prod =
      includeBase τ y * theta R ^ (L.map fun i => (b i).toNat).sum ∧
      filtered τ b r (L.length + (L.map fun i => (b i).toNat).sum) y ∧
      (L = [] → y = 1) := by
  induction L with
  | nil => exact ⟨1,by simp,by simp [filtered,Submodule.pow_zero,Ideal.one_eq_top],fun _ => rfl⟩
  | cons i L ih =>
    obtain ⟨y,hy,hm,h0⟩ := ih
    have hprod : filtered τ b r ((i::L).length + ((i::L).map fun j => (b j).toNat).sum)
        (r i * y) := by
      intro I hτ hr
      rw [List.length_cons,List.map_cons,List.sum_cons,add_comm L.length,add_add_add_comm]
      by_cases hl : L = []
      · rw [h0 hl,mul_one,hl]
        simpa using hr i
      · rw [Submodule.pow_add _ (Nat.ne_of_gt (Nat.add_pos_left
          (List.length_pos_iff.mpr hl) _))]
        exact Ideal.mul_mem_mul (hr i) (hm I hτ hr)
    rw [List.map_cons,List.prod_cons,hy,raised]
    by_cases h : b i = true
    · refine ⟨(-1 : ℂ)^f i • (τ (r i) * τ y),?_,?_,by simp⟩
      · simp only [h,ite_true,List.map_cons,List.sum_cons,Bool.toNat_true,theta_mul,
          smul_mul_assoc,map_smul,map_mul,pow_add,pow_one]
        rw [mul_assoc,← mul_assoc (theta R),theta_mul]
        simp only [mul_assoc]
      · intro I hτ hr
        rw [Algebra.smul_def,← map_mul]
        exact Ideal.mul_mem_left _ _ (map_ideal_power τ hτ _ _ (hprod I hτ hr))
    · refine ⟨r i * y,?_,hprod,by simp⟩
      simp [Bool.eq_false_iff.mpr h,map_mul,mul_assoc]

/-- The number of the factors with `θ`. -/
def marks : ℕ := ∑ i, (b i).toNat

/-- **The product of the coefficients** is `y θ^m`, where `m` is the number of the factors with `θ`.
-/
theorem raised_collect :
    ∃ y, collect f t (fun i => raised τ (f i) (b i) (r i)) Finset.univ =
      includeBase τ y * theta R ^ marks b ∧ filtered τ b r (n + marks b) y := by
  obtain ⟨y,hy,hm,_⟩ := raised_product τ f b r (indices Finset.univ)
  have hn : ((indices Finset.univ).map fun i => (b i).toNat).sum = marks b := by
    rw [indices_univ,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [hn,indices_univ,List.length_ofFn] at hm
  refine ⟨koszulPairs (fun i j => interchange (t i) (f j)) (indices Finset.univ) • y,?_,?_⟩
  · rw [collect,hy,hn,map_smul,smul_mul_assoc]
  · intro I hτ hr
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (hm I hτ hr)

/-- The coefficient of `θ` in `y θ^k` is zero for `k ≠ 1`. -/
theorem rightCoeff_power (y : R) (k : ℕ) (hk : k ≠ 1) :
    rightCoeff R (includeBase τ y * theta R ^ k) = 0 := by
  match k with
  | 0 => rw [pow_zero,mul_one,rightCoeff_base]
  | 1 => exact (hk rfl).elim
  | k+2 => rw [pow_add,theta_sq,mul_zero,mul_zero,map_zero]

end HTProof.Pairing.OddExtension
end
