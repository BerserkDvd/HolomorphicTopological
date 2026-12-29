module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Sums and products of first order in a second kind of terms

Layer A: finite sums, without graphs and without fields. They are used for statement D21 of
`SPEC.md`, for the terms of first order in a coupling whose coefficients have a factor with the
square zero.

* `sum_single_choice`: a sum over the maps to a disjoint union `Y ⊕ Z`, in which only the maps with
  at most one value in `Z` contribute.
* `prod_add_single`: a product of sums `x i + y i` in which the products of two of the `y i` are
  zero.
* `append_update_left`, `append_update_right`: two consecutive tuples in which one entry is
  replaced.
* `sum_eq_sum_of_unique`: two sums are equal if their terms are in bijection. The bijection is given
  by a relation which singles out one summation index for each term.
-/

@[expose] public section

namespace HTProof

open Function
open scoped Classical

section Maps

variable {I Y Z M : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [Fintype Z] [AddCommMonoid M]

/-- **A sum over maps with at most one value in `Z`.** Let `π` be a map from `Z` to `Y`. If the maps
with two values in `Z` do not contribute, the sum over all maps to `Y ⊕ Z` is the sum over the maps
`v` to `Y` and over the maps in which one value `v i` is replaced by an element `z` of `Z` with
`π z = v i`. -/
theorem sum_single_choice (π : Z → Y) (T : (I → Y ⊕ Z) → M)
    (hT : ∀ v i j, i ≠ j → (v i).isRight = true → (v j).isRight = true → T v = 0) :
    ∑ v, T v = ∑ v : I → Y, (T (Sum.inl ∘ v) +
      ∑ i, ∑ z with π z = v i, T (update (Sum.inl ∘ v) i (.inr z))) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    fun v : I → Y ⊕ Z => ∀ i, (v i).isLeft = true]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- the maps without a value in `Z`
    symm
    refine Finset.sum_of_injOn (fun v : I → Y => Sum.inl ∘ v) Sum.inl_injective.comp_left.injOn
      (fun v _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩))
      (fun v hv hn => ?_) fun v _ => rfl
    have h1 := (Finset.mem_filter.mp hv).2
    exact absurd ⟨fun i => (v i).getLeft (h1 i), Finset.mem_coe.mpr (Finset.mem_univ _),
      funext fun i => Sum.inl_getLeft _ (h1 i)⟩ hn
  · -- the maps with one value in `Z`
    have h1 : ∑ v : I → Y, ∑ i, ∑ z with π z = v i, T (update (Sum.inl ∘ v) i (.inr z)) =
        ∑ x : (I → Y) × I × Z with π x.2.2 = x.1 x.2.1,
          T (update (Sum.inl ∘ x.1) x.2.1 (.inr x.2.2)) := by
      simp only [Finset.sum_filter, Fintype.sum_prod_type]
    rw [h1]
    symm
    refine Finset.sum_of_injOn (fun x => update (Sum.inl ∘ x.1) x.2.1 (.inr x.2.2)) ?_ ?_ ?_
      fun _ _ => rfl
    · rintro ⟨v, i, z⟩ hx ⟨v', i', z'⟩ hx' he
      have h2 : π z = v i := (Finset.mem_filter.mp hx).2
      have h3 : π z' = v' i' := (Finset.mem_filter.mp hx').2
      dsimp only at he
      have h4 : i = i' := by
        by_contra hne
        have h5 := congrFun he i
        rw [update_self, update_of_ne hne] at h5
        exact Sum.inr_ne_inl h5
      subst h4
      have h5 : z = z' := by
        have h6 := congrFun he i
        rw [update_self, update_self] at h6
        exact Sum.inr_injective h6
      subst h5
      refine Prod.ext (funext fun j => ?_) rfl
      by_cases hj : j = i
      · subst hj
        exact h2.symm.trans h3
      · have h6 := congrFun he j
        rw [update_of_ne hj, update_of_ne hj] at h6
        exact Sum.inl_injective h6
    · rintro ⟨v, i, z⟩ -
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ?_⟩)
      have h2 := h i
      dsimp only at h2
      rw [update_self] at h2
      exact Bool.false_ne_true h2
    · intro v hv hn
      have h2 := (Finset.mem_filter.mp hv).2
      push Not at h2
      obtain ⟨i, hi⟩ := h2
      have h3 : (v i).isRight = true := by simpa using hi
      by_cases h4 : ∃ j, i ≠ j ∧ (v j).isRight = true
      · obtain ⟨j, hj, hj'⟩ := h4
        exact hT v i j hj h3 hj'
      · push Not at h4
        have h5 (j : I) (hj : j ≠ i) : (v j).isLeft = true := by simpa using h4 j hj.symm
        refine absurd ⟨(fun j => if hj : j = i then π ((v i).getRight h3) else
          (v j).getLeft (h5 j hj), i, (v i).getRight h3), ?_, funext fun j => ?_⟩ hn
        · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          dsimp only
          rw [dite_eq_left rfl]
        · dsimp only
          by_cases hj : j = i
          · subst hj
            rw [update_self, Sum.inr_getRight]
          · rw [update_of_ne hj, Function.comp_apply, dite_eq_right hj, Sum.inl_getLeft]

end Maps

section Pairs

variable {M : Type*} [AddCommMonoid M]

/-- The sum over the pairs with a given first entry. -/
theorem sum_sigma_fst {K : Type*} [Fintype K] {β : K → Type*} [∀ k, Fintype (β k)] (k : K)
    (f : (Σ k, β k) → M) : ∑ z with z.1 = k, f z = ∑ y, f ⟨k, y⟩ := by
  rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun y _ => ite_eq_left rfl
  · exact fun k' _ hk => Finset.sum_eq_zero fun y _ => ite_eq_right hk
  · exact fun hk => absurd (Finset.mem_univ k) hk

/-- **Two sums with the same terms.** Let `r a b c` be a relation. If every `c` which contributes to
`∑ F a c` belongs to exactly one `b`, if every `c` which contributes to `∑ F' b c` belongs to
exactly one `a`, and if `F a c = F' b c` for all related `a`, `b` and `c`, the two sums are
equal. -/
theorem sum_eq_sum_of_unique {A B C : Type*} [Fintype C] {s : Finset A} {t : Finset B}
    {F : A → C → M} {F' : B → C → M} (r : A → B → C → Prop)
    (h1 : ∀ a ∈ s, ∀ c, F a c ≠ 0 → ∃ b ∈ t, r a b c)
    (h1' : ∀ a ∈ s, ∀ c, F a c ≠ 0 → ∀ b ∈ t, ∀ b' ∈ t, r a b c → r a b' c → b = b')
    (h2 : ∀ b ∈ t, ∀ c, F' b c ≠ 0 → ∃ a ∈ s, r a b c)
    (h2' : ∀ b ∈ t, ∀ c, F' b c ≠ 0 → ∀ a ∈ s, ∀ a' ∈ s, r a b c → r a' b c → a = a')
    (h3 : ∀ a ∈ s, ∀ b ∈ t, ∀ c, r a b c → F a c = F' b c) :
    ∑ a ∈ s, ∑ c, F a c = ∑ b ∈ t, ∑ c, F' b c := by
  have e1 (a) (ha : a ∈ s) (c) : F a c = ∑ b ∈ t, if r a b c then F' b c else 0 := by
    by_cases h0 : F a c = 0
    · rw [h0, Finset.sum_eq_zero fun b hb => ?_]
      split_ifs with h
      exacts [(h3 a ha b hb c h).symm.trans h0, rfl]
    · obtain ⟨b, hb, h⟩ := h1 a ha c h0
      rw [Finset.sum_eq_single_of_mem b hb fun b' hb' hne => ite_eq_right fun h' =>
        hne (h1' a ha c h0 b' hb' b hb h' h), ite_eq_left h, h3 a ha b hb c h]
  have e2 (b) (hb : b ∈ t) (c) : F' b c = ∑ a ∈ s, if r a b c then F' b c else 0 := by
    by_cases h0 : F' b c = 0
    · rw [h0]
      simp only [ite_self, Finset.sum_const_zero]
    · obtain ⟨a, ha, h⟩ := h2 b hb c h0
      rw [Finset.sum_eq_single_of_mem a ha fun a' ha' hne => ite_eq_right fun h' =>
        hne (h2' b hb c h0 a' ha' a ha h' h), ite_eq_left h]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c _ => e1 a ha c,
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c _ => e2 b hb c]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]

end Pairs

/-- **A product of sums in which the products of two of the second terms are zero.** -/
theorem prod_add_single {L K : Type*} [DecidableEq L] [CommRing K] (s : Finset L) (x y : L → K)
    (h : ∀ i j, y i * y j = 0) :
    ∏ i ∈ s, (x i + y i) = ∏ i ∈ s, x i + ∑ i ∈ s, y i * ∏ j ∈ s.erase i, x j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∑ i ∈ s, y i * ∏ j ∈ (insert a s).erase i, x j =
        x a * ∑ i ∈ s, y i * ∏ j ∈ s.erase i, x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert fun h => ha (Finset.mem_of_mem_erase h)]
      ring
    have h2 : y a * ∑ i ∈ s, y i * ∏ j ∈ s.erase i, x j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, h, zero_mul]
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha,
      ih, h1]
    linear_combination h2

section Append

variable {α : Type*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α)

/-- An entry of the first one of two consecutive tuples is replaced. -/
theorem append_update_left (i : Fin a) (z : α) :
    Fin.append (update u i z) v = update (Fin.append u v) (Fin.castAdd b i) z := by
  refine eq_update_iff.mpr ⟨by rw [Fin.append_left, update_self], Fin.addCases (fun k hk => ?_)
    fun k _ => by rw [Fin.append_right, Fin.append_right]⟩
  rw [Fin.append_left, Fin.append_left, update_of_ne fun h => hk (congrArg _ h)]

/-- An entry of the second one of two consecutive tuples is replaced. -/
theorem append_update_right (j : Fin b) (z : α) :
    Fin.append u (update v j z) = update (Fin.append u v) (Fin.natAdd a j) z := by
  refine eq_update_iff.mpr ⟨by rw [Fin.append_right, update_self], Fin.addCases
    (fun k _ => by rw [Fin.append_left, Fin.append_left]) fun k hk => ?_⟩
  rw [Fin.append_right, Fin.append_right, update_of_ne fun h => hk (congrArg _ h)]

end Append

end HTProof
end
