module

public import HTProof.Fields.IntrinsicReindexSign
public import HTProof.Fields.IntrinsicReversal

/-!
# The Wick factor of a theory with a defect for another order of the letters

Layer F, for statement D8 of `SPEC.md`, section 7. Let the letters be listed in another order, given
by a permutation `π`. Every letter stays at its vertex. An edge is reversed if its two letters
change their order. The propagators of the bulk and of the defect are assumed to be graded symmetric
(`Compatible`).

* `colors_reindex`: the defect edges are mapped to the defect edges.
* `pair_reindex`: if two letters change their order, their pairing is multiplied by `-1` if both
  letters are odd, and by `(-1)^k`, where `k` is the dimension of the defect for a defect edge and
  the dimension of the bulk for a bulk edge.
* `wick_transport`: the Wick factor is multiplied by the signs of the permutations of the odd
  letters at each vertex, of the edges (`suspendedOrder`) and of the odd letters which are not
  paired, and by the sign `reversal` of the reversed edges.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
set_option maxHeartbeats 420000
variable {ι κ R : Type} {n m m' k k' l h t r s : ℕ}

open Within

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (D : Finset (Fin (n+1)))
  (a : Fin l → ι ⊕ κ) {w w' : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}
  (u : Reindex w w' π) (p : Matching w)

/-- An edge is a defect edge after the permutation of the letters if and only if it is one
before. -/
theorem colors_reindex (i : Fin p.val.card) :
    u.edges p i ∈ colors D w' (a ∘ π.symm) (u.move p) ↔ i ∈ colors D w a p := by
  rw [colors,colors,Finset.mem_filter,Finset.mem_filter,u.oriented_edge]
  split <;> simp [intrinsicEdge,internal,u.owner,and_comm,and_assoc]

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible)
include u hG hA

/-- **The pairing of two letters after a permutation of the letters.** The propagators are graded
symmetric. -/
theorem pair_reindex (e : Edge l) (he : (ofLex e).1 < (ofLex e).2) :
    pair G A D w' (a ∘ π.symm) (transportEdge π e) =
      (if π (ofLex e).2 < π (ofLex e).1 then
        (-1 : ℂ)^(if intrinsicEdge D w a e then h+t else h+r+(t+s)) else 1) *
      letterSign (oddPlaces (Sum.elim G.odd A.odd) a ∩ ends e) π * pair G A D w a e := by
  rw [carry_ordered he,ends,letterSign_pair _ _ he]
  by_cases hπ : π (ofLex e).2 < π (ofLex e).1
  · have hg (i j) : G.pair j i = (-1 : ℂ)^(h+r+(t+s)) * Operator.exchange G.odd i j * G.pair i j :=
      hG i j
    have ha (i j) : A.pair j i = (-1 : ℂ)^(h+t) * Operator.exchange A.odd i j * A.pair i j :=
      hA i j
    obtain ⟨x,hx⟩ : ∃ x, a (ofLex e).1 = x := ⟨_,rfl⟩
    obtain ⟨y,hy⟩ : ∃ y, a (ofLex e).2 = y := ⟨_,rfl⟩
    cases x <;> cases y
    · rename_i i j
      simp [pair,hπ,he.ne,he.ne',oddPlaces,intrinsicEdge,hx,hy,hg i j,Operator.exchange]
    · simp [pair,hπ,he.ne,he.ne',hx,hy]
    · simp [pair,hπ,he.ne,he.ne',hx,hy]
    · rename_i i j
      by_cases hu : w (ofLex e).1 ∈ D <;> by_cases hv : w (ofLex e).2 ∈ D <;>
        simp [pair,hπ,he.ne,he.ne',oddPlaces,internal,u.owner,intrinsicEdge,hx,hy,
          hu,hv,ha i j,Operator.exchange]
  · simp [pair,hπ,internal,u.owner]
    cases a (ofLex e).1 <;> cases a (ofLex e).2 <;> simp
    split_ifs <;> first | rfl | symm; apply ite_eq_left; assumption | symm; apply ite_eq_right; assumption

/-- The product of the pairings after a permutation of the letters: it is multiplied by the sign
`reversal` of the reversed edges and by the signs of the permutations of the odd letters within the
pairs. -/
theorem pair_product_reindex :
    ∏ e ∈ (u.move p).val, pair G A D w' (a ∘ π.symm) e =
      reversal (colors D w a p) (Reindex.turned π p) h t r s *
        (∏ i, letterSign (oddPlaces (Sum.elim G.odd A.odd) a ∩ ends (label p i)) π) *
        ∏ e ∈ p.val, pair G A D w a e := by
  rw [← prod_labels,← prod_labels p,← (u.edges p).prod_comp,reversal,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [u.edges_apply,pair_reindex G A D a u hG hA _ (p.prop.ordered _ (label_mem p i))]
  simp [Reindex.turned,Graph.Defect.Intrinsic.edgeDegree,colors]

/-- **The Wick factor of a theory with a defect for another order of the letters.** -/
theorem wick_transport (hd : 0 < h+t) :
    wickFactor (oddPlaces (Sum.elim G.odd A.odd) (a ∘ π.symm))
      (pair G A D w' (a ∘ π.symm)) (u.move p) =
    withinSign (oddPlaces (Sum.elim G.odd A.odd) a) w π *
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p *
      (suspendedOrder (colors D w a p) (u.edges p) h t r s *
        (letterSign (oddPlaces (Sum.elim G.odd A.odd) (a ∘ freeLabel p)) (u.free p) *
          reversal (colors D w a p) (Reindex.turned π p) h t r s)) := by
  have hs : oddPlaces (Sum.elim G.odd A.odd) (a ∘ freeLabel p) =
      freeOdd p (oddPlaces (Sum.elim G.odd A.odd) a) := by
    ext
    simp [oddPlaces,freeOdd]
  rw [oddPlaces_move,hs]
  exact wick_reindex u p _ _ _ (pair_product_reindex G A D a u p hG hA) (rank_degree G A D a p hd)

end HTProof.Pairing.Defect.Intrinsic.Momentum
end
