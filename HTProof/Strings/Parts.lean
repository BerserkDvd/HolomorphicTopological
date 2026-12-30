module

public import HTProof.Strings.Operator
public import Mathlib.Algebra.Module.Torsion.Field

/-!
# The numbers of words and of letters

For section 8 of `SPEC.md`. `part odd e r` are the combinations of products of `e`
cyclic words with `r` letters in total. The operator `V = splitting κ` removes two letters and adds
a word (`splitting_lowered`), and `Δ = joining κ` removes two letters and a word
(`joining_lowered`). On products with fewer than two letters both vanish. Combinations with
different numbers of words are independent (`eq_zero_of_sum_parts`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Point (par)

variable {I : Type} (odd : I → Bool)

/-- The products of `e` cyclic words with `r` letters in total. -/
inductive Monomial : ℕ → ℕ → Str odd → Prop
  | one : Monomial 0 0 1
  | cons (w : List I) {e r : ℕ} {x : Str odd} (h : Monomial e r x) :
      Monomial (e + 1) (w.length + r) (word odd w * x)

/-- The combinations of products of `e` cyclic words with `r` letters in total. -/
def part (e r : ℕ) : Submodule ℂ (Str odd) := Submodule.span ℂ {x | Monomial odd e r x}

/-- The combinations of products of `e` cyclic words with two letters less than `r` in total. -/
def lowered (e : ℕ) : ℕ → Submodule ℂ (Str odd)
  | 0 => ⊥
  | 1 => ⊥
  | r + 2 => part odd e r

variable {odd}

theorem part_le {e r : ℕ} {S : Submodule ℂ (Str odd)} (h : ∀ x, Monomial odd e r x → x ∈ S) :
    part odd e r ≤ S := Submodule.span_le.mpr h

theorem one_mem_part : (1 : Str odd) ∈ part odd 0 0 := Submodule.subset_span .one

theorem scalar_mem_part (z : ℂ) : algebraMap ℂ (Str odd) z ∈ part odd 0 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ one_mem_part

theorem word_mul_part (w : List I) {e r : ℕ} {x : Str odd} (hx : x ∈ part odd e r) :
    word odd w * x ∈ part odd (e + 1) (w.length + r) := by
  suffices h : part odd e r ≤
      (part odd (e + 1) (w.length + r)).comap (LinearMap.mulLeft ℂ (word odd w)) from h hx
  exact part_le fun x hx => Submodule.subset_span (hx.cons w)

theorem word_mem_part (w : List I) : word odd w ∈ part odd 1 w.length := by
  simpa using word_mul_part w one_mem_part

theorem mul_mem_part {e r e' r' : ℕ} {x y : Str odd} (hx : x ∈ part odd e r)
    (hy : y ∈ part odd e' r') : x * y ∈ part odd (e + e') (r + r') := by
  suffices h : part odd e r ≤
      (part odd (e + e') (r + r')).comap (LinearMap.mulRight ℂ y) from h hx
  clear hx
  refine part_le fun x hx => ?_
  change x * y ∈ part odd (e + e') (r + r')
  induction hx with
  | one => simpa using hy
  | cons w _ ih =>
    rw [mul_assoc, add_right_comm _ 1, add_assoc w.length]
    exact word_mul_part w ih

theorem lowered_eq_zero {e r : ℕ} {x : Str odd} (h : x ∈ lowered odd e r) (hr : r < 2) : x = 0 := by
  match r, hr with
  | 0, _ => exact h
  | 1, _ => exact h

theorem word_mul_lowered (w : List I) {e r : ℕ} {x : Str odd} (hx : x ∈ lowered odd e r) :
    word odd w * x ∈ lowered odd (e + 1) (w.length + r) := by
  match r with
  | 0 => rw [lowered_eq_zero hx (by omega), mul_zero]; exact zero_mem _
  | 1 => rw [lowered_eq_zero hx (by omega), mul_zero]; exact zero_mem _
  | r + 2 => exact word_mul_part w hx

theorem lowered_mul_part {e r e' r' : ℕ} {x y : Str odd} (hx : x ∈ lowered odd e r)
    (hy : y ∈ part odd e' r') : x * y ∈ lowered odd (e + e') (r + r') := by
  match r with
  | 0 => rw [lowered_eq_zero hx (by omega), zero_mul]; exact zero_mem _
  | 1 => rw [lowered_eq_zero hx (by omega), zero_mul]; exact zero_mem _
  | r + 2 =>
    rw [add_right_comm]
    exact mul_mem_part hx hy

/-! ## The operators -/

theorem cuts_mem {S : Submodule ℂ (Str odd)} {F : List I → I → List I → Str odd} {w : List I}
    (h : ∀ x j y, w = x ++ j :: y → F x j y ∈ S) : cuts F w ∈ S := by
  induction w generalizing F with
  | nil => exact zero_mem _
  | cons i w ih =>
    exact add_mem (h [] i w rfl) (ih fun x j y hw => h (i :: x) j y (by rw [hw]; rfl))

theorem around_mem {S : Submodule ℂ (Str odd)} {g : List I → Str odd} {w : List I}
    (h : ∀ i u, (i :: u).length = w.length → g (i :: u) ∈ S) : around odd g w ∈ S := by
  rw [around_cuts]
  refine cuts_mem fun x j y hw => Submodule.smul_mem _ _ (h j (y ++ x) ?_)
  rw [hw]
  simp only [List.length_cons, List.length_append]
  omega

variable (κ : Kernel odd)

theorem split_mem (w : List I) : split κ (word odd) w ∈ lowered odd 2 w.length := by
  refine Submodule.smul_mem _ _ (around_mem fun i u hu => ?_)
  rw [← hu]
  refine cuts_mem fun x j y hw => Submodule.smul_mem _ _ ?_
  have h := mul_mem_part (word_mem_part (odd := odd) x) (word_mem_part y)
  have e : (i :: u).length = x.length + y.length + 2 := by
    rw [hw]
    simp only [List.length_cons, List.length_append]
    omega
  rw [e]
  exact h

theorem join_mem (w w' : List I) :
    join κ (word odd) w w' ∈ lowered odd 1 (w.length + w'.length) := by
  refine around_mem fun i u hu => around_mem fun j v hv => Submodule.smul_mem _ _ ?_
  have h := word_mem_part (odd := odd) (u ++ v)
  have e : w.length + w'.length = (u ++ v).length + 2 := by
    rw [← hu, ← hv]
    simp only [List.length_cons, List.length_append]
    omega
  rw [e]
  exact h

/-- `V` removes two letters and adds a word. -/
theorem splitting_lowered {e r : ℕ} {x : Str odd} (hx : x ∈ part odd e r) :
    splitting κ x ∈ lowered odd (e + 1) r := by
  suffices h : part odd e r ≤ (lowered odd (e + 1) r).comap (splitting κ) from h hx
  clear hx
  refine part_le fun x hx => ?_
  change splitting κ x ∈ lowered odd (e + 1) r
  induction hx with
  | one =>
    rw [← map_one (algebraMap ℂ (Str odd)), splitting, deriv_scalar]
    exact zero_mem _
  | cons w hx ih =>
    rename_i e r x
    rw [splitting_mul, splitting_word, twist_word, smul_mul_assoc]
    refine add_mem ?_ (Submodule.smul_mem _ _ (word_mul_lowered w ih))
    rw [show e + 1 + 1 = 2 + e by omega]
    exact lowered_mul_part (split_mem κ w) (Submodule.subset_span hx)

theorem joinWord_lowered (w : List I) {e r : ℕ} {x : Str odd} (hx : x ∈ part odd e r) :
    joinWord κ w x ∈ lowered odd e (w.length + r) := by
  suffices h : part odd e r ≤ (lowered odd e (w.length + r)).comap (joinWord κ w) from h hx
  clear hx
  refine part_le fun x hx => ?_
  change joinWord κ w x ∈ lowered odd e (w.length + r)
  induction hx with
  | one =>
    rw [← map_one (algebraMap ℂ (Str odd)), joinWord_scalar]
    exact zero_mem _
  | cons w' hx ih =>
    rename_i e r x
    rw [joinWord_cons]
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · rw [add_comm e, ← add_assoc]
      exact lowered_mul_part (join_mem κ w w') (Submodule.subset_span hx)
    · rw [add_left_comm]
      exact word_mul_lowered w' ih

private theorem joining_monomial {e r : ℕ} {x : Str odd} (hx : Monomial odd e r x) :
    (e = 0 → joining κ x = 0) ∧ ∀ e', e = e' + 1 → joining κ x ∈ lowered odd e' r := by
  induction hx with
  | one => exact ⟨fun _ => by simpa using joining_scalar κ 1, fun e' h => absurd h (by omega)⟩
  | cons w hx ih =>
    rename_i e r x
    refine ⟨fun h => absurd h (by omega), fun e' h => ?_⟩
    obtain rfl : e = e' := by omega
    rw [joining_cons]
    refine add_mem (joinWord_lowered κ w (Submodule.subset_span hx)) (Submodule.smul_mem _ _ ?_)
    cases e with
    | zero => rw [ih.1 rfl, mul_zero]; exact zero_mem _
    | succ e => exact word_mul_lowered w (ih.2 e rfl)

/-- `Δ` removes two letters and a word. -/
theorem joining_lowered {e r : ℕ} {x : Str odd} (hx : x ∈ part odd (e + 1) r) :
    joining κ x ∈ lowered odd e r := by
  suffices h : part odd (e + 1) r ≤ (lowered odd e r).comap (joining κ) from h hx
  exact part_le fun x hx => (joining_monomial κ hx).2 e rfl

/-- `Δ` vanishes if there are no words. -/
theorem joining_zero {r : ℕ} {x : Str odd} (hx : x ∈ part odd 0 r) : joining κ x = 0 := by
  suffices h : part odd 0 r ≤ LinearMap.ker (joining κ) from h hx
  exact part_le fun x hx => (joining_monomial κ hx).1 rfl

theorem twist_part (k : ℕ) {e r : ℕ} {x : Str odd} (hx : x ∈ part odd e r) :
    twist odd k x ∈ part odd e r := by
  suffices h : part odd e r ≤ (part odd e r).comap (twist odd k).toLinearMap from h hx
  clear hx
  refine part_le fun x hx => ?_
  change twist odd k x ∈ part odd e r
  induction hx with
  | one => rw [map_one]; exact one_mem_part
  | cons w _ ih =>
    rw [map_mul, twist_word, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (word_mul_part w ih)

/-! ## Independence -/

variable (odd) in
/-- Multiply every word by two. -/
def double : Str odd →ₐ[ℂ] Str odd :=
  lift odd (fun w => (2 : ℂ) • word odd w)
    (fun u v => by
      rw [smul_mul_smul_comm, word_comm, smul_mul_smul_comm, smul_comm])
    ((word_cyclic odd).smul 2)

theorem double_part {e r : ℕ} {x : Str odd} (hx : x ∈ part odd e r) :
    double odd x = (2 : ℂ) ^ e • x := by
  suffices h : part odd e r ≤
      LinearMap.ker ((double odd).toLinearMap - (2 : ℂ) ^ e • LinearMap.id) from
    sub_eq_zero.mp (h hx)
  clear hx
  refine part_le fun x hx => ?_
  change double odd x - (2 : ℂ) ^ e • x = 0
  rw [sub_eq_zero]
  induction hx with
  | one => rw [map_one, pow_zero, one_smul]
  | cons w _ ih =>
    rw [map_mul, ih, double, lift_word, smul_mul_smul_comm, pow_succ']

/-- Combinations of products with different numbers of words are independent. -/
theorem eq_zero_of_sum_parts {α : Type*} {T : Finset α} {e r : α → ℕ} (he : Set.InjOn e T)
    {x : α → Str odd} (hx : ∀ a ∈ T, x a ∈ part odd (e a) (r a)) (h : ∑ a ∈ T, x a = 0) :
    ∀ a ∈ T, x a = 0 := by
  classical
  induction T using Finset.induction_on generalizing x with
  | empty => simp
  | insert a T ha ih =>
    have hT : Set.InjOn e T := he.mono (by simp)
    have hx' : ∀ b ∈ T, x b ∈ part odd (e b) (r b) := fun b hb =>
      hx b (Finset.mem_insert_of_mem hb)
    have h₂ : ∑ b ∈ T, ((2 : ℂ) ^ e b - 2 ^ e a) • x b = 0 := by
      have h₁ := congrArg (double odd) h
      rw [map_zero, map_sum, Finset.sum_congr rfl fun b hb => double_part (hx b hb)] at h₁
      have h₃ : (2 : ℂ) ^ e a • x a + ∑ b ∈ T, (2 : ℂ) ^ e a • x b = 0 := by
        rw [← Finset.smul_sum, ← smul_add, ← Finset.sum_insert ha, h, smul_zero]
      rw [Finset.sum_insert ha] at h₁
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← sub_eq_zero.mpr (h₁.trans h₃.symm)]
      abel
    have h₃ : ∀ b ∈ T, x b = 0 := fun b hb => by
      refine (smul_eq_zero.mp (ih hT (fun b hb => Submodule.smul_mem _ _ (hx' b hb)) h₂ b hb))
        |>.resolve_left fun hc => ha ?_
      have hp : (2 : ℕ) ^ e b = 2 ^ e a := by exact_mod_cast sub_eq_zero.mp hc
      rw [← he (by simp [hb]) (by simp) (Nat.pow_right_injective le_rfl hp)]
      exact hb
    rw [Finset.sum_insert ha, Finset.sum_eq_zero h₃, add_zero] at h
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact h
    · exact h₃ b hb

end HTProof.Strings
end
