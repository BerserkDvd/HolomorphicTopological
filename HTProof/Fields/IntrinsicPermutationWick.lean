module

public import HTProof.Fields.IntrinsicPermutationSign

/-!
# Transferring a coloured matching

Both endpoints retain their colours and owners. The scalar pairings
are unchanged. Each new inversion of pairs contributes the product
of their suspended propagator degrees in the sign exponent.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
set_option maxHeartbeats 900000
variable {ι κ R : Type} {n m m' k k' l h t r s : ℕ}

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (D : Finset (Fin (n+1)))
  (a : Fin l → ι ⊕ κ) {w : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}
  (u : Reindex w w π) (p : Matching w) (hv : Within w π)
include hv

theorem colors_move (i : Fin p.val.card) :
    u.edges p i ∈ colors D w (a ∘ π.symm) (u.move p) ↔ i ∈ colors D w a p := by
  simp only [colors,Finset.mem_filter]
  simp [intrinsicEdge,u.oriented_edge,turned_empty p hv,internal,u.owner]

theorem pair_move :
    ∏ e ∈ (u.move p).val, pair G A D w (a ∘ π.symm) e = ∏ e ∈ p.val, pair G A D w a e := by
  rw [← prod_labels,← prod_labels p,← (u.edges p).prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [pair,u.oriented_edge,turned_empty p hv,internal,u.owner]
  cases a (ofLex (label p i)).1 <;> cases a (ofLex (label p i)).2 <;> simp
  split_ifs <;> first | rfl | symm; apply ite_eq_left; assumption | symm; apply ite_eq_right; assumption

def suspendedOrder (E : Finset (Fin m)) (e : Fin m ≃ Fin m') (h t r s : ℕ) :=
  weightedOrder e (Graph.Defect.Intrinsic.reduced (Graph.Defect.Intrinsic.edgeDegree E h t r s))

theorem colored_wick_move (hd : 0 < h+t) :
    wickFactor (oddPlaces (Sum.elim G.odd A.odd) (a ∘ π.symm))
      (pair G A D w (a ∘ π.symm)) (u.move p) =
    letterSign (oddPlaces (Sum.elim G.odd A.odd) a) π *
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p *
      (suspendedOrder (colors D w a p) (u.edges p) h t r s * freeSign G A a u p) := by
  have hs : oddPlaces (Sum.elim G.odd A.odd) (a ∘ freeLabel p) =
      freeOdd p (oddPlaces (Sum.elim G.odd A.odd) a) := by
    ext
    simp [oddPlaces,freeOdd]
  rw [oddPlaces_move,freeSign,hs,← hv.input_sign,u.source_sign]
  exact wick_order u p hv _ _ (pair_move G A D a u p hv) (rank_degree G A D a p hd)

end HTProof.Pairing.Defect.Intrinsic.Momentum
end
