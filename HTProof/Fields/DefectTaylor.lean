module

public import HTProof.Fields.TaylorRegroup

/-!
# Summing the proper cuts with independent tuples

Section 7, D3. Identify each proper block with a value on two
tuples and transfer the cutoff on total arity to a rectangular
sum. An empty exterior or fewer than two inner vertices give zero.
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
