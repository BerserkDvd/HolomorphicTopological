module

public import HTProof.Fields.IntrinsicReversal

/-!
# Reordering Wick pairs with nonuniform edge degrees
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
set_option maxHeartbeats 750000
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
set_option maxHeartbeats 420000
variable {ι κ R : Type} {n m m' k k' l h t r s : ℕ}

open Within

variable {w w' : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}
  (u : Reindex w w' π) (p : Matching w) {σ : Finset (Fin l)} {d : Fin p.val.card → ℕ}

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
