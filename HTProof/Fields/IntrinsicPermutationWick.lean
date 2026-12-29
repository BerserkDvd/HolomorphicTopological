module

public import HTProof.Fields.IntrinsicLambdaMatching
public import HTProof.Fields.IntrinsicPermutationSign
public import HTProof.Fields.IntrinsicWickSplit

/-!
# The Wick factor under a permutation of the letters at the vertices

Layer F, for statement D8 of `SPEC.md`, section 7. Let the letters be permuted such that each letter
stays at its vertex and the order of any two letters at different vertices does not change. A
matching `p` is mapped to the matching `u.move p` with the same pairs of letters, but its edges have
other numbers.

* `colors_move`: the defect edges are mapped to the defect edges.
* `pair_move`: the product of the pairings does not change.
* `colored_wick_move`: the Wick factor is multiplied by three signs. They are the sign of the
  permutation of the odd letters, the sign `suspendedOrder` of the permutation of the edges, and the
  sign of the permutation of the odd letters which are not paired (`freeSign`).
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

/-- An edge is a defect edge after the permutation if and only if it is one before. -/
theorem colors_move (i : Fin p.val.card) :
    u.edges p i ∈ colors D w (a ∘ π.symm) (u.move p) ↔ i ∈ colors D w a p := by
  simp only [colors,Finset.mem_filter]
  simp [intrinsicEdge,u.oriented_edge,turned_empty p hv,internal,u.owner]

/-- The product of the pairings does not change under the permutation of the letters. -/
theorem pair_move :
    ∏ e ∈ (u.move p).val, pair G A D w (a ∘ π.symm) e = ∏ e ∈ p.val, pair G A D w a e := by
  rw [← prod_labels,← prod_labels p,← (u.edges p).prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [pair,u.oriented_edge,turned_empty p hv,internal,u.owner]
  cases a (ofLex (label p i)).1 <;> cases a (ofLex (label p i)).2 <;> simp
  split_ifs <;> first | rfl | symm; apply ite_eq_left; assumption | symm; apply ite_eq_right; assumption

/-- **The sign of the renumbering `e` of the edges**: the product of `(-1)^(d_i d_j)` over all pairs
of edges whose order is reversed. Here `d_i` is the dimension of the defect plus one if `i` is in
the set `E` of the defect edges, and the dimension of the bulk plus one if not. It has the parity of
the degree of the propagator. -/
def suspendedOrder (E : Finset (Fin m)) (e : Fin m ≃ Fin m') (h t r s : ℕ) :=
  weightedOrder e (Graph.Defect.Intrinsic.reduced (Graph.Defect.Intrinsic.edgeDegree E h t r s))

/-- **The Wick factor after a permutation of the letters within their vertices** is multiplied by
the signs of the permutations of the odd letters, of the edges and of the odd letters which are not
paired. -/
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
