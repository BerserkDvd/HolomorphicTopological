module

public import HTProof.Universal.GraphCollisionSign
public import HTProof.Analysis.GrassmannShuffle

/-!
# The marked edge and the two shuffles

Layer U, statement U8(d). Count the slot shuffle and the shuffle of
the time monomial with the marked time omitted. Moving the mark from
the ambient numbering to the inner numbering restores the missing
inversions of that time. This gives the edge part of the insertion sign.
-/

@[expose] public section

namespace HTProof.Graph.Split

variable {n m s r a b : ℕ} {G : Graph (n + 1) (m + 1)}
  (S : G.Split s r (a + 1) b) {E : Finset (Fin (m + 1))}
  (hE : ∀ i, i ∈ E ↔ ∃ j, S.ein j = i)

include hE in
theorem isLeft_iff (i) : (S.edge i).isLeft = true ↔ i ∈ E := by
  rw [hE]
  constructor
  · intro h
    rcases he : S.edge i with j | j
    · exact ⟨j, by rw [ein, ← he, Equiv.symm_apply_apply]⟩
    · simp [he] at h
  · rintro ⟨j,rfl⟩
    rw [edge_ein]
    rfl

include hE in
theorem slotInv_eq (H T : ℕ) : S.slotInv H T = (H + T) ^ 2 * crossings E Eᶜ := by
  have h₁ : (List.finRange (m + 1)).toFinset.filter (fun i => (S.edge i).isLeft = true) = E := by
    ext i
    simp [S.isLeft_iff hE]
  have h₂ : (List.finRange (m + 1)).toFinset.filter (fun i => ¬(S.edge i).isLeft = true) = Eᶜ := by
    ext i
    simp [S.isLeft_iff hE]
  rw [slotInv, slotList, Grassmann.invCount_blocks (fun i => (S.edge i).isLeft = true),
    Grassmann.invCount_ordered _ _ (List.sortedLT_finRange _).pairwise, h₁, h₂]
  simp [compList, crossings]

/-- The time generators of the face in ambient order, without the mark. -/
def markedTimes (e : Fin (a + 1)) :=
  (List.finRange (m + 1)).filter fun i => decide (i ≠ S.ein e)

def timeInv (e : Fin (a + 1)) :=
  Grassmann.invCount (fun i => (S.edge i).isLeft = true) (S.markedTimes e)

include hE in
theorem timeInv_eq (e : Fin (a + 1)) : S.timeInv e = crossings (E.erase (S.ein e)) Eᶜ := by
  have he := (hE _).mpr ⟨e,rfl⟩
  have h₁ : (S.markedTimes e).toFinset.filter (fun i => (S.edge i).isLeft = true) =
      E.erase (S.ein e) := by
    ext i
    simp [markedTimes, S.isLeft_iff hE]
  have h₂ : (S.markedTimes e).toFinset.filter (fun i => ¬(S.edge i).isLeft = true) = Eᶜ := by
    ext i
    by_cases hi : i = S.ein e <;> simp [markedTimes, hi, S.isLeft_iff hE, he]
  rw [timeInv, Grassmann.invCount_ordered _ (S.markedTimes e) (by
    exact (List.sortedLT_finRange _).pairwise.filter _),
    h₁, h₂]
  rfl

include hE in
theorem timeInv_mark (hi : StrictMono S.ein) (e : Fin (a + 1)) :
    S.timeInv e + (S.ein e).val = crossings E Eᶜ + e.val := by
  have he := (hE _).mpr ⟨e,rfl⟩
  have hcard : (E.filter fun i => i < S.ein e).card = e.val := by
    rw [← Fin.card_Iio e]
    symm
    refine Finset.card_bij (fun i _ => S.ein i) ?_ (fun _ _ _ _ h => hi.injective h) ?_
    · intro i h
      exact Finset.mem_filter.mpr ⟨(hE _).mpr ⟨i,rfl⟩, hi (Finset.mem_Iio.mp h)⟩
    · intro j hj
      obtain ⟨hj,hlt⟩ := Finset.mem_filter.mp hj
      obtain ⟨i,rfl⟩ := (hE _).mp hj
      exact ⟨i,Finset.mem_Iio.mpr (hi.lt_iff_lt.mp hlt),rfl⟩
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.Iio (S.ein e)) (· ∈ E)
  have h₁ : (Finset.Iio (S.ein e)).filter (· ∈ E) = E.filter (· < S.ein e) := by
    ext i
    simp [and_comm]
  have h₂ : (Finset.Iio (S.ein e)).filter (· ∉ E) = Eᶜ.filter (· < S.ein e) := by
    ext i
    simp [and_comm]
  rw [h₁,h₂,Fin.card_Iio,hcard] at hc
  rw [S.timeInv_eq hE, crossings, crossings, ← Finset.add_sum_erase E _ he]
  omega

include hE in
/-- The actual slot and time shuffle exponents, including the mark. -/
theorem marked_shuffle_sign (hi : StrictMono S.ein) (e : Fin (a + 1)) (H T : ℕ) :
    (-1 : ℂ) ^ (S.ein e).val * (-1) ^ S.slotInv H T * (-1) ^ S.timeInv e =
      (-1 : ℂ) ^ ((H + T + 1) * crossings E Eᶜ) * (-1) ^ e.val := by
  have hp := S.timeInv_mark hE hi e
  have hu : (-1 : ℂ) ^ ((H + T) ^ 2 * crossings E Eᶜ) =
      (-1 : ℂ) ^ ((H + T) * crossings E Eᶜ) := by
    rw [pow_mul, pow_mul, sq, pow_mul]
    rcases Nat.even_or_odd (H + T) with he | ho
    · simp [he.neg_one_pow]
    · simp [ho.neg_one_pow]
  rw [S.slotInv_eq hE, hu, mul_comm _ ((-1 : ℂ) ^ ((H + T) * crossings E Eᶜ)), mul_assoc,
    ← pow_add, Nat.add_comm (S.ein e).val, hp, pow_add, ← mul_assoc, ← pow_add, Nat.add_mul (H + T) 1,
    one_mul]

end HTProof.Graph.Split

namespace HTProof.Graph

variable {n m s a H T : ℕ} (G : Graph (n + 1) (m + 1))
  (C : Finset (Fin (n + 1))) (hc : C.card = s + 1) (he : (G.edgeSet C).card = a + 1)

/-- At the contributing form degrees, the product of the vertex sign,
the block interchange sign, the slot and time shuffles, and the ambient
mark equals the insertion sign times the inner mark. -/
theorem collision_order_sign (hτ : G.tau H T C = 0) (e : Fin (a + 1)) (p : ℕ)
    (hp : p + (H + T - 1) * (G.edgeSet C)ᶜ.card = (H + T) * (Cᶜ.card + 1)) :
    let S := G.collisionSplit C hc he
    let d := H + T
    (((Equiv.Perm.sign (vertexOrder C hc) : ℤˣ) : ℤ) : ℂ) ^ d *
      (-1 : ℂ) ^ (d * (a + 1) * p + a * (d * (Cᶜ.card + 1))) *
      ((-1 : ℂ) ^ (S.ein e).val * (-1) ^ S.slotInv H T * (-1) ^ S.timeInv e) =
        G.insertionSign C d * (-1 : ℂ) ^ e.val := by
  have hin : (H + T) * (a + 1) = (H + T) * s + (a + 1 - 1) := by
    rw [tau, hc, ← G.edgeSet_card, he] at hτ
    rw [Nat.add_sub_cancel]
    push_cast at hτ
    zify
    linarith
  dsimp only
  have hp' := insertion_block_parity hin hp
  rw [Nat.add_sub_cancel] at hp'
  rw [Split.marked_shuffle_sign _ (G.collisionSplit_mem C hc he) (G.collisionSplit_ein C hc he),
    hp', vertexOrder_sign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_mul, insertionSign, hc, Nat.add_sub_cancel,
    pow_add _ (_ + _) _, pow_add _ (_ * _) _, Nat.mul_comm (vertexCrossings C) (H + T)]
  ring

end HTProof.Graph
