module

public import HTProof.Fields.IntrinsicPermutationSign

/-!
# The sign of the pairs for another order of all letters

Layer F, for statement D8 of `SPEC.md`, section 7. Let the letters be listed in another order in
which also the letters at different vertices can change places. The two letters of a pair can then
change their order, and the edges get other numbers. This file computes the change of the Wick
factor for pairs which can have different parities (`wick_reindex`). The permutations which preserve
the order of any two letters at different vertices are treated in `IntrinsicPermutationSign.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
set_option maxHeartbeats 750000
open Graph TensorProduct MvPolynomial Koszul
set_option maxHeartbeats 420000
variable {ι κ R : Type} {n m m' k k' l h t r s : ℕ}

open Within

variable {w w' : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}
  (u : Reindex w w' π) (p : Matching w) {σ : Finset (Fin l)} {d : Fin p.val.card → ℕ}

/-- The sign for sorting the odd letters from the order of the pairs of `p` to that of the pairs
after the permutation `π` of the letters: the sign of the renumbering of the pairs times those of
the permutations within the pairs and among the letters which are not paired. The number of the odd
letters in the pair `i` has the parity of `d i`. -/
theorem packed_reindex (he : ∀ i, (-1 : ℂ)^(count σ (rankOf p) i.castSucc) = (-1 : ℂ)^(d i)) :
    signs σ (grouped (rankOf p)) (Pairing.pull π (grouped (rankOf (u.move p)))) =
      weightedOrder (u.edges p) d * withinSign σ (rankOf p) π := by
  rw [signs_cross σ (grouped (rankOf p)) (Pairing.pull π (grouped (rankOf (u.move p))))
    (by simp [grouped]) (fun _ _ hij => grouped_rev hij _)
    (fun _ _ hij => grouped_rev (π.injective.ne hij) (rankOf (u.move p))),
    ← weighted_edges he,withinSign_eq,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [cross,Pairing.pull,grouped,u.rank_move,edgeCross,(rankMap_inj _).eq_iff]
  by_cases hij : rankOf p i = rankOf p j
  · simp [hij]
  · simp [hij,Ne.symm hij]

/-- **The Wick factor for another order of the letters.** It is multiplied by the signs of the
permutations of the odd letters at each vertex, of the pairs, and of the odd letters which are not
paired, and by a number `δ`. It is assumed that the product of the pairings changes by `δ` and by
the signs of the permutations of the odd letters within the pairs, and that the number of the odd
letters in the pair `i` has the parity of `d i`. -/
theorem wick_reindex (η η' : Edge l → ℂ) (δ : ℂ)
    (hp : ∏ e ∈ (u.move p).val, η' e = δ *
      (∏ i, letterSign (σ ∩ ends (label p i)) π) * ∏ e ∈ p.val, η e)
    (he : (∏ e ∈ p.val, η e) ≠ 0 →
      ∀ i, (-1 : ℂ)^(count σ (rankOf p) i.castSucc) = (-1 : ℂ)^(d i)) :
    wickFactor (σ.map π.toEmbedding) η' (u.move p) =
      withinSign σ w π * wickFactor σ η p *
        (weightedOrder (u.edges p) d * (letterSign (freeOdd p σ) (u.free p) * δ)) := by
  rw [wickFactor,wickFactor,hp,signs_pull]
  by_cases hz : ∏ e ∈ p.val, η e = 0
  · simp [hz]
  have hs := u.source_sign σ
  rw [signs_symm] at hs
  rw [← hs,← mul_assoc (signs σ (Pairing.pull π (grouped w')) (grouped w)),signs_trans]
  have hk := packed_reindex u p (he hz)
  rw [u.within_packed] at hk
  rw [← signs_trans _ _ (grouped (rankOf p)) _,hk]
  have ha : (∏ i, letterSign (σ ∩ ends (label p i)) π) *
      (∏ i, letterSign (σ ∩ ends (label p i)) π) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp only [letterSign_sq,Finset.prod_const_one]
  generalize (∏ i, letterSign (σ ∩ ends (label p i)) π) = c at *
  linear_combination (signs σ (Pairing.pull π (grouped w')) (grouped (rankOf p)) *
    weightedOrder (u.edges p) d * letterSign (freeOdd p σ) (u.free p) *
    δ * (∏ e ∈ p.val, η e)) * ha
end HTProof.Pairing.Defect.Intrinsic.Momentum
end
