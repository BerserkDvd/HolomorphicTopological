module

public import HTProof.Universal.GraphQuadraticTheorem
public import HTProof.Universal.GraphInsertionTrace

/-!
# The signs of U7 and U8(d) agree

Layer U, for statement U7 of `SPEC.md`, section 3. The proof of the quadratic identities gives the
sign `Graph.quadraticSign`, and the limit of the lower faces in U8(d) gives the sign
`Graph.insertionSign`. They are equal, if the induced graph on the set `C` of vertices and the
contracted graph are both Laman (`Graph.quadraticSign_eq_insertionSign`). So U7 and U8(d) hold with
the same sign `σ(Γ, S)`.
-/

@[expose] public section

namespace HTProof.Graph

private theorem block_parity {d s r a b : ℕ} (hd : 0 < d)
    (hin : d * (a + 1) = d * s + a) (hout : d + 1 + (d - 1) * b = d * (r + 1)) :
    (-1 : ℂ) ^ (a * (d * r + 1)) = (-1 : ℂ) ^ (d * s * (d * (r + 1))) := by
  have h := insertion_block_parity (a := a + 1) (by simpa using hin) hout
  have he : Even (d * (a + 1) * (d + 1)) := by
    have he := Nat.even_mul_pred_self (d + 1)
    rw [Nat.add_sub_cancel] at he
    rw [mul_comm _ (d + 1), ← mul_assoc]
    exact he.mul_right _
  have he' : Even (a * (d - 1)) := by
    have hs : s ≤ a + 1 := Nat.le_of_mul_le_mul_left (by rw [hin]; omega) hd
    have ha : a = d * (a + 1 - s) := by
      rw [Nat.mul_sub, hin, Nat.add_sub_cancel_left]
    rw [ha, mul_right_comm]
    exact (Nat.even_mul_pred_self d).mul_right _
  rw [Nat.add_sub_cancel, pow_add, he.neg_one_pow, one_mul] at h
  rw [← h, show a * (d * (r + 1)) = a * (d * r + 1) + a * (d - 1) by
    rw [← Nat.mul_add, Nat.mul_add d r 1, Nat.mul_one, Nat.add_assoc, Nat.add_sub_cancel' hd],
    pow_add, he'.neg_one_pow, mul_one]

variable {n m H T : ℕ} (G : Graph (n + 1) (m + 1)) {C : Finset (Fin (n + 1))}

/-- **The two signs are equal**, if the induced graph on `C` and the contracted graph are Laman. -/
theorem quadraticSign_eq_insertionSign (hd : 0 < H + T) (hC : C ∈ G.properLamanSets H T)
    (hq : (G.contract C).Laman H T) :
    G.quadraticSign C (H + T) = G.insertionSign C (H + T) := by
  obtain ⟨_,he,hl⟩ := G.mem_properLamanSets.mp hC
  have hi := (G.tau_induced_univ C).symm.trans hl.1
  have h := hq.1
  have hall : (G.contract C).edgeSet Finset.univ = Finset.univ := by ext; simp [Graph.mem_edgeList]
  rw [tau, ← G.edgeSet_card, G.collision_card he, G.collision_edge_card he] at hi
  rw [tau, ← edgeSet_card, hall, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin] at h
  have hin : (H + T) * ((G.edgeSet C).card - 1 + 1) =
      (H + T) * (C.card - 1) + ((G.edgeSet C).card - 1) := by
    generalize C.card - 1 = s at *
    generalize (G.edgeSet C).card - 1 = a at *
    push_cast at hi
    zify
    linarith
  have hout : H + T + 1 + (H + T - 1) * (G.edgeSet C)ᶜ.card =
      (H + T) * (Cᶜ.card + 1) := by
    zify [hd]
    push_cast at h
    linarith
  unfold quadraticSign insertionSign
  rw [pow_add, pow_add _ ((H + T + 1) * _), block_parity hd hin hout,
    pow_add _ (_ + _) _, pow_add _ ((H + T) * (C.card - 1) * _) _]
  ac_rfl

end HTProof.Graph
