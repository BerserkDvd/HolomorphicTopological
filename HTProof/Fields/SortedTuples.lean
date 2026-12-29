module

public import HTProof.Fields.DefectLambdaWeights

/-!
# Sorting the tuples of bulk and defect terms

Layer F, for statement D8 of `SPEC.md`, section 7. The entries of a tuple come from two finite sets,
`α` for the bulk and `γ` for the defect. It can be sorted, with the entries from `α` first. For a
function of tuples that does not depend on the order of the entries, the sum over all tuples with
the factor `1/n!` is the sum over the sorted ones with the factor `1/(b! a!)`, for `b` entries from
`α` and `a` from `γ` (`Momentum.separate_types`).

`sum_ordered` is the form used for the vector field on the coupling of a defect. The function
vanishes if all entries are of the same kind and if there are too many of them, so the sum runs over
all `b, a ≥ 1` below a bound.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect
open scoped Classical

variable {α γ M : Type} [AddCommGroup M]

/-- A sum over `k = b + a` with `b, a ≥ 1`, cut off at `k < N`, as a sum over `b` and `a`. -/
theorem sum_square (F : ℕ → ℕ → M) (N : ℕ) (h0 : ∀ j, F 0 j = 0) (h1 : ∀ i, F i 0 = 0)
    (h2 : ∀ i j, N ≤ i+j+2 → F (i+1) (j+1) = 0) :
    ∑ k ∈ Finset.range (N-2), ∑ i ∈ Finset.antidiagonal (k+2), F i.1 i.2 =
      ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range N, F (b+1) (a+1) := by
  have he (k : ℕ) : ∑ i ∈ Finset.antidiagonal (k+2), F i.1 i.2 =
      ∑ i ∈ Finset.antidiagonal k, F (i.1+1) (i.2+1) := by
    rw [Finset.Nat.sum_antidiagonal_succ, h0, zero_add, Finset.Nat.sum_antidiagonal_succ', h1,
      zero_add]
  simp only [he]
  rw [← Finset.sum_product', ← Finset.sum_biUnion fun i _ j _ hij => Finset.disjoint_left.mpr
    fun p hi hj => hij ((Finset.mem_antidiagonal.mp hi).symm.trans (Finset.mem_antidiagonal.mp hj))]
  refine Finset.sum_subset (fun p hp => ?_) fun p _ hp => h2 _ _ ?_
  · obtain ⟨k, hk, hp⟩ := Finset.mem_biUnion.mp hp
    rw [Finset.mem_antidiagonal] at hp
    rw [Finset.mem_range] at hk
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · by_contra hn
    exact hp (Finset.mem_biUnion.mpr ⟨p.1+p.2, Finset.mem_range.mpr (by omega),
      Finset.mem_antidiagonal.mpr rfl⟩)

/-- In a sorted tuple the entries from the second set are the last ones. -/
theorem marked_sorted {i j : ℕ} (x : Fin i → α) (y : Fin j → γ) :
    marked (Fin.append (Sum.inl ∘ x) (Sum.inr ∘ y)) = Finset.univ.map (Fin.natAddEmb i) := by
  ext v
  refine Fin.addCases (fun v => ?_) (fun v => ?_) v
  · have hv (k : Fin j) : Fin.natAdd i k ≠ Fin.castAdd j v := fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    simp [marked, hv]
  · simp [marked]

variable [Fintype α] [Fintype γ] [Module ℂ M]

/-- **Sorting the tuples in a finite sum.** Let `T` be a function of nonempty tuples which does not
depend on their order. It vanishes on tuples with entries of only one kind and on tuples with `N` or
more entries. -/
theorem sum_ordered {T : ∀ n, (Fin (n+1) → α ⊕ γ) → M} {N : ℕ}
    (hT : ∀ n e (π : Equiv.Perm (Fin (n+1))), T n (e ∘ π) = T n e)
    (h0 : ∀ n e, ¬ ((marked e).Nonempty ∧ (marked e)ᶜ.Nonempty) → T n e = 0)
    (hN : ∀ n e, N ≤ n+1 → T n e = 0) :
    ∑ k ∈ Finset.range (N-2), (Nat.factorial (k+2) : ℂ)⁻¹ • ∑ e : Fin (k+2) → α ⊕ γ, T (k+1) e =
      ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range N,
        ((Nat.factorial (b+1) : ℂ) * Nat.factorial (a+1))⁻¹ •
          ∑ x : Fin (b+1) → α, ∑ y : Fin (a+1) → γ,
            T (b+1+a) (Fin.append (n := a+1) (Sum.inl ∘ x) (Sum.inr ∘ y)) := by
  let S : ∀ n, (Fin n → α ⊕ γ) → M := fun
    | 0, _ => 0
    | n+1, e => T n e
  have hS (n) (e : Fin n → α ⊕ γ) (π : Equiv.Perm (Fin n)) : S n (e ∘ π) = S n e := by
    cases n with
    | zero => rfl
    | succ n => exact hT n e π
  have h1 (n) (e : Fin n → α ⊕ γ) (he : ¬ ((marked e).Nonempty ∧ (marked e)ᶜ.Nonempty)) :
      S n e = 0 := by
    cases n with
    | zero => rfl
    | succ n => exact h0 n e he
  let F (i j : ℕ) : M := ((Nat.factorial i : ℂ) * Nat.factorial j)⁻¹ • Momentum.blocks S i j
  have hF (i j : ℕ) (hz : ∀ (x : Fin i → α) (y : Fin j → γ),
      S (i+j) (Fin.append (Sum.inl ∘ x) (Sum.inr ∘ y)) = 0) : F i j = 0 := by
    simp only [F, Momentum.blocks, hz, Finset.sum_const_zero, smul_zero]
  have hs (k : ℕ) : (Nat.factorial (k+2) : ℂ)⁻¹ • ∑ e : Fin (k+2) → α ⊕ γ, S (k+2) e =
      ∑ i ∈ Finset.antidiagonal (k+2), F i.1 i.2 := by
    rw [Momentum.separate_types S hS, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, ← mul_inv]; rfl
  refine (Finset.sum_congr rfl fun k _ => hs k).trans
    (sum_square F N (fun j => hF _ _ fun x y => h1 _ _ fun hh => ?_)
      (fun i => hF _ _ fun x y => h1 _ _ fun hh => ?_) fun i j hn => hF _ _ fun x y => ?_)
  · obtain ⟨v, hv⟩ := hh.2
    rw [marked_sorted, Finset.mem_compl] at hv
    exact hv (Fin.addCases (fun k => k.elim0) (fun k => Finset.mem_map_of_mem _
      (Finset.mem_univ k)) v)
  · rw [marked_sorted] at hh
    simpa using hh.1
  · exact hN _ _ (show N ≤ i+1+j+1 by omega)

end HTProof.Pairing.Defect
end
