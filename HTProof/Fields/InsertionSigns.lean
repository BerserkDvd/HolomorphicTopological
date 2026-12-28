module

public import HTProof.Universal.GraphInsertionTrace

/-!
# The insertion sign in terms of the field orders

Layer F, statement F1. Move the vertices of the inner operation to
the end of the input list and its contractions to the beginning of
the edge list. The two Koszul signs, times the sign of the inner
diagonal, give the orientation of U7 and U8(d). The parity of each
input is d and the parity of each contraction is d − 1.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph

variable {n m : ℕ}

theorem crossings_sum (A B : Finset (Fin n)) (h : Disjoint A B) :
    crossings A B + crossings B A = A.card * B.card := by
  unfold crossings
  simp only [Finset.card_filter]
  rw [Finset.sum_comm (s := B), ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ A, ∑ _j ∈ B, 1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases lt_or_gt_of_ne (show i ≠ j from fun hij =>
        Finset.disjoint_left.mp h hi (hij.symm ▸ hj)) with hij | hij <;> simp [hij, hij.not_gt]
    _ = _ := by simp

private theorem crossings_union (A B D : Finset (Fin n)) (h : Disjoint B D) :
    crossings A (B ∪ D) = crossings A B + crossings A D := by
  simp only [crossings, Finset.card_filter, Finset.sum_union h, Finset.sum_add_distrib]

theorem relative_crossings (C : Finset (Fin n)) (hc : C.Nonempty) :
    ∃ z, (C.card - 1) * Cᶜ.card + vertexCrossings C = crossings Cᶜ C + 2 * z := by
  let R := C.filter fun i => ∃ j ∈ C, i < j
  have hR : R = C.erase (C.max' hc) := by
    ext i
    rw [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hi,j,hj,hij⟩
      exact ⟨(hij.trans_le (C.le_max' j hj)).ne,hi⟩
    · rintro ⟨hne,hi⟩
      exact ⟨hi,_,C.max'_mem hc,lt_of_le_of_ne (C.le_max' i hi) hne⟩
  have hr : R.card = C.card - 1 := by rw [hR, Finset.card_erase_of_mem (C.max'_mem hc)]
  have hs : R ⊆ C := Finset.filter_subset _ _
  have hd : Disjoint R Cᶜ := Finset.disjoint_left.mpr fun _ hi h =>
    Finset.mem_compl.mp h (hs hi)
  have h := crossings_sum R Cᶜ hd
  have h' := crossings_union Cᶜ R (C \ R) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hs] at h'
  refine ⟨crossings R Cᶜ, ?_⟩
  change _ + (crossings R Cᶜ + crossings Cᶜ (C \ R)) = _
  rw [← hr, ← h, h']
  ring

theorem square_sign (d z : ℕ) :
    (-1 : ℂ) ^ (d * d * z) = (-1 : ℂ) ^ (d * z) := by
  cases d with
  | zero => simp
  | succ d =>
    rw [show (d+1)*(d+1)*z = (d+1)*z + (d+1)*d*z by ring, pow_add]
    have h := Nat.even_mul_pred_self (d+1)
    rw [Nat.add_sub_cancel] at h
    rw [(h.mul_right z).neg_one_pow, mul_one]

/-- The sign for swapping two ordered blocks of objects of degree d. -/
noncomputable def shuffleSign (d : ℕ) (A B : Finset (Fin n)) :=
  (-1 : ℂ) ^ (d * d * crossings A B)

theorem field_sign (G : Graph n m) (C : Finset (Fin n)) (hc : C.Nonempty)
    {d : ℕ} (hd : 0 < d) :
    G.insertionSign C d =
      (-1 : ℂ) ^ (d * (C.card - 1)) * shuffleSign d Cᶜ C *
        shuffleSign (d - 1) (G.edgeSet C) (G.edgeSet C)ᶜ := by
  obtain ⟨z,hz⟩ := relative_crossings C hc
  let e := crossings (G.edgeSet C) (G.edgeSet C)ᶜ
  have he : (-1 : ℂ) ^ ((d+1)*e) = (-1 : ℂ) ^ ((d-1)*e) := by
    rw [show d+1 = d-1+2 by omega, add_mul, pow_add, (even_two_mul e).neg_one_pow, mul_one]
  unfold insertionSign shuffleSign
  rw [pow_add _ (_ + _) _, he, square_sign (d-1), square_sign d, pow_add,
    show d * (C.card - 1) * (d * (Cᶜ.card + 1)) =
      d * d * ((C.card - 1) * (Cᶜ.card + 1)) by ring, square_sign, ← pow_add, ← mul_add,
    show (C.card - 1) * (Cᶜ.card + 1) + vertexCrossings C =
      (C.card - 1) + (crossings Cᶜ C + 2*z) by rw [← hz]; ring,
    mul_add, pow_add, mul_add d (crossings Cᶜ C), pow_add,
    ((even_two_mul z).mul_left d).neg_one_pow, mul_one]

end HTProof.Pairing
