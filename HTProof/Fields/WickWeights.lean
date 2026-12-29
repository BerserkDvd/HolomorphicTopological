module

public import HTProof.Fields.MarkedVertex
public import HTProof.Fields.MatchingLetters
public import HTProof.Fields.WickSigns

/-!
# Wick weights and the odd parameter

Layer F, statement F1 for two brackets. In each operation take the
diagonal sign of U8(d). Put the marked input last and write θ to
the left of the inner result. Moving θ to the front crosses exactly
the odd symbols at exterior vertices. This sign cancels the outer
diagonal. The remaining sign is the insertion sign times the sign
of the full pairing.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph Koszul

variable {l n m : ℕ} {w : Fin l → Fin (n+1)}

noncomputable def rankOf (p : Matching w) (i : Fin l) : Fin (p.val.card+1) :=
  Sum.elim Fin.castSucc (Sum.elim Fin.castSucc (fun _ => Fin.last _)) (places p i)

theorem rank_fibre (p : Matching w) (j : Fin p.val.card) (i : Fin l) :
    rankOf p i = j.castSucc ↔ i ∈ ends (label p j) := by
  have hs : (places p).symm (.inl j) = (ofLex (label p j)).1 := rfl
  have ht : (places p).symm (.inr (.inl j)) = (ofLex (label p j)).2 := rfl
  rw [ends, Finset.mem_insert, Finset.mem_singleton, ← hs, ← ht,
    Equiv.eq_symm_apply, Equiv.eq_symm_apply]
  unfold rankOf
  rcases places p i with x|x|x <;> simp [(Fin.castSucc_lt_last j).ne.symm]

theorem rank_inside (p : Matching w) (C : Finset (Fin (n+1))) (i : Fin l)
    (h : rankOf p i ∈ marked ((graph p).edgeSet C)) : w i ∈ C := by
  obtain ⟨j,hj,he⟩ := Finset.mem_map.mp h
  have hi := (rank_fibre p j i).mp he.symm
  have hv := (label_internal C p j).mpr hj
  rw [ends, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact hv.1
  · exact hv.2

variable (s : Finset (Fin l)) (η : Edge l → ℂ)

/-- Only pairs of the parity of the propagator occur with nonzero coefficient. -/
def PairParity (d : ℕ) : Prop :=
  ∀ e, η e ≠ 0 → (-1 : ℂ) ^ (s ∩ ends e).card = (-1 : ℂ) ^ (d-1)

theorem rank_parity (p : Matching w) {d : ℕ} (hp : PairParity s η d)
    (h : ∏ e ∈ p.val, η e ≠ 0) : EdgeParity s (rankOf p) d := by
  intro j
  have he : (s.filter fun i => rankOf p i = j.castSucc) = s ∩ ends (label p j) := by
    ext i
    rw [Finset.mem_filter, rank_fibre, Finset.mem_inter]
  rw [count, he]
  exact hp _ ((Finset.prod_ne_zero_iff.mp h) _ (label_mem p j))

/-- Normalize a bracket by its diagonal face. -/
noncomputable def diagonal (d N : ℕ) := (-1 : ℂ) ^ (d * (d * (N-1)))

theorem diagonal_eq (G : Graph (n+1) m) (d : ℕ) :
    diagonal d (n+1) = G.insertionSign Finset.univ d := by
  rw [insertionSign_univ, diagonal, Nat.add_sub_cancel]

noncomputable def thetaSign (w : Fin l → Fin (n+1)) (C : Finset (Fin (n+1))) :=
  (-1 : ℂ) ^ (s.filter fun i => w i ∉ C).card

theorem theta_diagonal {d : ℕ} (hw : Parity s w d) (C : Finset (Fin (n+1))) :
    thetaSign s w C * diagonal d (Cᶜ.card + 1) = 1 := by
  have h := fibres_pow s w Cᶜ
  unfold Parity at hw
  simp only [Finset.mem_compl, hw, Finset.prod_const, ← pow_mul] at h
  rw [thetaSign, h, diagonal, Nat.add_sub_cancel, ← mul_assoc, square_sign, ← mul_pow]
  simp

/-- Field factor for one pairing after packing the pairs. -/
noncomputable def wickFactor (p : Matching w) :=
  signs s (grouped w) (grouped (rankOf p)) * ∏ e ∈ p.val, η e

/-- Signs and scalar pairings in the order of the two operations. -/
noncomputable def nestedFactor (C : Finset (Fin (n+1))) (a : Inside w C)
    (b : Outside C a.val) (d : ℕ) :=
  let p := glue C ⟨a,b⟩
  thetaSign s w C * diagonal d (Cᶜ.card + 1) * diagonal d C.card *
    nestedSigns s w (rankOf p) C ((graph p).edgeSet C) *
      (∏ e ∈ a.val.val, η e) * ∏ e ∈ b.val.val, η e

theorem nestedFactor_eq (C : Finset (Fin (n+1))) (a : Inside w C)
    (b : Outside C a.val) {d : ℕ} (hw : Parity s w d) (hp : PairParity s η d) :
    nestedFactor s η C a b d =
      blockSign (graph (glue C ⟨a,b⟩)) C d * wickFactor s η (glue C ⟨a,b⟩) := by
  let p := glue C ⟨a,b⟩
  have hd : Disjoint a.val.val b.val.val :=
    Finset.disjoint_left.mpr fun e hi ho => not_internal C b.val ho (a.prop e hi)
  have he : (∏ e ∈ a.val.val, η e) * (∏ e ∈ b.val.val, η e) = ∏ e ∈ p.val, η e :=
    (Finset.prod_union hd).symm
  unfold nestedFactor wickFactor
  dsimp only
  rw [mul_assoc _ (∏ e ∈ a.val.val, η e), he, theta_diagonal s hw]
  by_cases h : ∏ e ∈ p.val, η e = 0
  · simp only [p] at h
    simp [p,h]
  · rw [wick s w (rankOf p) C _ hw (rank_parity s η p hp h) (rank_inside p C),
      diagonal, ← mul_assoc d d, square_sign]
    unfold blockSign
    dsimp only [p]
    ring

end HTProof.Pairing
