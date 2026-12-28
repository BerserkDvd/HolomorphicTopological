module

public import HTProof.Fields.MoveSigns

/-!
# Graded symmetry of the Wick bracket in the letters of each input

Layer F, statements F1 and F2. Renumbering the letters sends every
matching to a unique matching. The edge permutation contributes
twice, as does the permutation of the surviving odd symbols. The
only remaining sign is the Koszul sign of the input reordering.
-/

@[expose] public section

namespace HTProof.Pairing

open Koszul MvPolynomial
open scoped Classical

variable {l n H T b : ℕ} {w : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}
  {s : Finset (Fin l)} {η η' : Edge l → ℂ}
  {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A} {L L' : Letters d l}

namespace Within

variable (h : Within w π) (p : Matching w)

theorem move_factor (hp : PairParity s η b) (hη : ∀ e, η' (onEdges π e) = η e) :
    wickFactor (s.map π.toEmbedding) η' (h.move p) =
      letterSign s π * wickFactor s η p *
        (edgeOrder (h.edges p) b * letterSign (freeOdd p s) (h.free p)) := by
  have he : ∏ e ∈ (h.move p).val, η' e = ∏ e ∈ p.val, η e := by
    simp [Within.move, Finset.prod_map, hη]
  rw [wickFactor, wickFactor, he, signs_pull]
  by_cases hz : ∏ e ∈ p.val, η e = 0
  · simp [hz]
  rw [← h.packed_sign p (rank_parity s η p hp hz), ← h.input_sign,
    signs_symm s (grouped w) (pull π (grouped w))]
  rw [← mul_assoc, mul_right_comm _ (∏ e ∈ p.val, η e), signs_trans, signs_trans]

theorem free_super (hL : Super s L) : Super (freeOdd p s) (freeLetters p L) := by
  intro i j u v
  simpa [freeLetters,freeOdd] using hL (freeLabel p i) (freeLabel p j) u v

theorem move_term (hd : 0 < H+T) (hp : PairParity s η (H+T))
    (hη : ∀ e, η' (onEdges π e) = η e) (hs : Super s L) (hL : ∀ i, L'.jet (π i) = L.jet i)
    (hbar : A) (P : Jets (Fin l) H) :
    wickTerm (h.move p) (s.map π.toEmbedding) η' L' hbar T (rename (Prod.map π id) P) =
      letterSign s π • wickTerm p s η L hbar T P := by
  have hf (i) : (freeLetters (h.move p) L').jet (h.free p i) = (freeLetters p L).jet i := by
    simp [freeLetters,h.free_apply,hL]
  have hc : (h.move p).val.card = p.val.card := by simp [Within.move]
  rw [wickTerm_apply, wickTerm_apply]
  change hbar ^ _ * (_ • (freeLetters (h.move p) L').realize (wickJet (h.move p) T _)) =
    _ • (hbar ^ _ * (_ • (freeLetters p L).realize (wickJet p T P)))
  rw [h.move_jet p hd, map_smul, Letters.realize_move (free_super p hs) _ hf,
    h.move_factor p hp hη, ← mul_smul_comm]
  simp only [smul_smul]
  rw [show loops (n+1) (h.move p).val.card = loops (n+1) p.val.card by rw [hc]]
  congr 2
  have ha := edgeOrder_sq (h.edges p) (H+T)
  have hc' := letterSign_sq (freeOdd p s) (h.free p)
  generalize edgeOrder (h.edges p) (H+T) = a, letterSign (freeOdd p s) (h.free p) = c at *
  linear_combination (letterSign s π * diagonal (H+T) (n+1) * wickFactor s η p) *
    (c^2 * ha + hc')

end Within

theorem wickBracket_move (h : Within w π) (hd : 0 < H+T) (hp : PairParity s η (H+T))
    (hη : ∀ e, η' (onEdges π e) = η e) (hs : Super s L) (hL : ∀ i, L'.jet (π i) = L.jet i)
    (hbar : A) (P : Jets (Fin l) H) :
    wickBracket w (s.map π.toEmbedding) η' L' hbar T (rename (Prod.map π id) P) =
      letterSign s π • wickBracket w s η L hbar T P := by
  rw [wickBracket, wickBracket, LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum]
  rw [← Equiv.sum_comp h.equiv]
  exact Finset.sum_congr rfl fun p _ => h.move_term p hd hp hη hs hL hbar P

end HTProof.Pairing
