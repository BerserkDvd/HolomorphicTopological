module

public import HTProof.Fields.TaylorRegroup

/-!
# A sum over proper subsets as a sum over two tuples

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). This is a formula for exponential
generating functions. A function `K` of two tuples, of lengths `i` and `j`, is given, for example
the tuples of the words at the vertices outside a set `C` and in `C`. Its value for a tuple `e` and
a set `C` of indices is that on the entries of `e` outside `C` and in `C`. The sum of these values
over all tuples of length `n` and all proper subsets `C`, with the factor `1/n!`, is a sum over the
two tuples independently, with the factors `1/i!` and `1/j!` (`proper_regroup`). Here `K` is zero
for `i = 0` and for `j < 2`, and the values are zero for tuples of length at least `b`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Taylor
open scoped Classical

variable {β M : Type} [Fintype β] [AddCommGroup M] [Module ℂ M]
  (K : Family β M) (b : ℕ)
  (A : ∀ {n : ℕ}, Finset (Fin (n+1)) → (Fin (n+1) → β) → M)
  (he : ∀ i j x y, i = 0 ∨ j < 2 → K i j x y = 0)
  (hc : ∀ {n : ℕ} (C : Finset (Fin (n+1))), C ≠ Finset.univ →
    ∀ e, cutValue K e C = A C e)
  (hl : ∀ {n : ℕ} (C : Finset (Fin (n+1))) e, b ≤ n+1 → A C e = 0)

include he hc hl in
/-- The sum for two tuples of lengths `i` and `j` is zero if `i = 0`, if `j < 2`, or if `i + j` is
at least `b`. -/
theorem weight_of_proper (i j : ℕ) (h : i = 0 ∨ j < 2 ∨ b ≤ i+j) :
    weight K i j = 0 := by
  rw [weight]
  suffices total K i j = 0 by rw [this,smul_zero,smul_zero]
  by_cases hs : i = 0 ∨ j < 2
  · exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => he i j x y hs
  have hb : b ≤ i+j := by omega
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨C,_,hi⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (i+(j+1))))) (n := j+1) (by simp)
    have ho : Cᶜ.card = i := by rw [Finset.card_compl,Fintype.card_fin,hi]; omega
    have hp : C ≠ Finset.univ := by
      intro h'
      rw [h',Finset.card_univ,Fintype.card_fin] at hi
      omega
    refine (congrArg₂ (total K) ho hi).symm.trans ?_
    rw [← split_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [hc C hp e,hl C e hb]

include he hc in
/-- The sum over the tuples of length `k+2` and their proper subsets is the sum over two tuples of
total length `k+2`. -/
theorem proper_diagonal (k : ℕ) :
    (Nat.factorial (k+2) : ℂ)⁻¹ •
      ∑ C ∈ Finset.univ.erase (Finset.univ : Finset (Fin (k+2))),
        ∑ x : Fin Cᶜ.card → β, ∑ z : Fin C.card → β, A C ((splitTuple C).symm (x,z)) =
      ∑ j ∈ Finset.range (k+2+1), weight K (k+2-j) j := by
  rw [diagonal_sum_eq]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  refine congrArg (_ • ·) ?_
  have h₁ (C : Finset (Fin (k+2))) (hp : C ≠ Finset.univ) :
      ∑ x : Fin Cᶜ.card → β, ∑ z : Fin C.card → β,
        A C ((splitTuple C).symm (x,z)) = ∑ e, cutValue K e C := by
    simp_rw [hc C hp]
    rw [← (splitTuple C).symm.sum_comp (A C),Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl (fun C hC => h₁ C (Finset.mem_erase.mp hC).1)).trans ?_
  refine Finset.sum_subset (Finset.erase_subset _ _) fun C hC hn => ?_
  have hu : C = Finset.univ := by
    by_contra hp
    exact hn (Finset.mem_erase.mpr ⟨hp,hC⟩)
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [cutValue]
  exact he _ _ _ _ (Or.inl (by simp [hu]))

include he hc hl in
/-- **The sum over tuples and proper subsets of their indices is a sum over two independent
tuples**, of the lengths `i+1` and `j+2`. The values are zero for tuples of length at least `b`. -/
theorem proper_regroup :
    ∑ k ∈ Finset.range (b-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
      ∑ C ∈ Finset.univ.erase (Finset.univ : Finset (Fin (k+2))),
        ∑ x : Fin Cᶜ.card → β, ∑ z : Fin C.card → β, A C ((splitTuple C).symm (x,z)) =
    ∑ i ∈ Finset.range (b-3), ∑ j ∈ Finset.range (b-2), weight K (i+1) (j+2) := by
  have hw := weight_of_proper K b A he hc hl
  rw [regroup _ _ hw]
  simp_rw [proper_diagonal K A he hc]
  cases h : b-2 with
  | zero => simp [show b-3 = 0 by omega]
  | succ k =>
    rw [Finset.sum_range_succ',show b-3 = k by omega]
    suffices ∑ j ∈ Finset.range (0+2+1), weight K (0+2-j) j = 0 by rw [this,add_zero]
    exact Finset.sum_eq_zero fun j _ => hw _ _ (by omega)

end HTProof.Pairing.Taylor
end
