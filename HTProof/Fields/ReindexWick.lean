module

public import HTProof.Fields.ReindexSigns
public import HTProof.Fields.GradedWick

/-!
# Independence of the global lettering of a Wick bracket

Layer F, statements F1 and F2. Each pair reversal contributes one
sign from its odd ends and one from its reflected propagator. They
cancel the change of the scalar pairing. Only changes of order
within the separate input operators have a sign.
-/

@[expose] public section

namespace HTProof.Pairing

open Koszul Graph MvPolynomial
open scoped Classical

variable {l n H T b : ℕ} {w w' : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}
  {s : Finset (Fin l)} {η η' : Edge l → ℂ}
  {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A} {L L' : Letters d l}

def Transports (π : Equiv.Perm (Fin l)) (s : Finset (Fin l)) (b : ℕ)
    (η η' : Edge l → ℂ) : Prop :=
  ∀ e, (ofLex e).1 < (ofLex e).2 → η' (transportEdge π e) =
    (if π (ofLex e).2 < π (ofLex e).1 then (-1 : ℂ)^b else 1) *
      letterSign (s ∩ ends e) π * η e

/-- A product over the pairs of a matching in terms of their numbers. -/
theorem prod_labels {K : Type*} [CommMonoid K] (p : Matching w) (f : Edge l → K) :
    ∏ i, f (label p i) = ∏ e ∈ p.val, f e := by
  rw [← Finset.prod_coe_sort p.val f]
  exact Fintype.prod_equiv (p.val.orderIsoOfFin rfl).toEquiv (fun i => f (label p i))
    (fun e => f e.val) fun _ => rfl

namespace Reindex

variable (h : Reindex w w' π) (p : Matching w)

theorem pair_product (hη : Transports π s b η η') :
    ∏ e ∈ (h.move p).val, η' e = orientation (turned π p) b *
      (∏ i, letterSign (s ∩ ends (label p i)) π) * ∏ e ∈ p.val, η e := by
  rw [← prod_labels, ← prod_labels p η, ← (h.edges p).prod_comp, orientation,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h.edges_apply, hη _ (p.prop.ordered _ (label_mem p i))]
  simp [turned]

theorem factor (hp : PairParity s η b) (hη : Transports π s b η η') :
    wickFactor (s.map π.toEmbedding) η' (h.move p) =
      withinSign s w π * wickFactor s η p * (edgeOrder (h.edges p) b *
        orientation (turned π p) b * letterSign (freeOdd p s) (h.free p)) := by
  rw [wickFactor, wickFactor, h.pair_product p hη, signs_pull]
  by_cases hz : ∏ e ∈ p.val, η e = 0
  · simp [hz]
  have hs := h.source_sign s
  rw [signs_symm] at hs
  rw [← hs, ← mul_assoc (signs s (pull π (grouped w')) (grouped w)), signs_trans]
  have hk := h.packed_sign p (rank_parity s η p hp hz)
  rw [h.within_packed] at hk
  rw [← signs_trans _ _ (grouped (rankOf p)) _, hk]
  have ha : (∏ i, letterSign (s ∩ ends (label p i)) π) *
      (∏ i, letterSign (s ∩ ends (label p i)) π) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp only [letterSign_sq,Finset.prod_const_one]
  generalize (∏ i, letterSign (s ∩ ends (label p i)) π) = c at *
  linear_combination (signs s (pull π (grouped w')) (grouped (rankOf p)) *
    edgeOrder (h.edges p) b * letterSign (freeOdd p s) (h.free p) *
    orientation (turned π p) b * (∏ e ∈ p.val, η e)) * ha

theorem term (hd : 0 < H+T) (hp : PairParity s η (H+T))
    (hη : Transports π s (H+T) η η') (hs : Super s L) (hL : ∀ i, L'.jet (π i) = L.jet i)
    (hbar : A) (P : Jets (Fin l) H) :
    wickTerm (h.move p) (s.map π.toEmbedding) η' L' hbar T (rename (Prod.map π id) P) =
      withinSign s w π • wickTerm p s η L hbar T P := by
  have hf (i) : (freeLetters (h.move p) L').jet (h.free p i) = (freeLetters p L).jet i := by
    simp [freeLetters,h.free_apply,hL]
  have hc : (h.move p).val.card = p.val.card := by simp [move]
  rw [wickTerm_apply, wickTerm_apply]
  change hbar ^ _ * (_ • (freeLetters (h.move p) L').realize (wickJet (h.move p) T _)) =
    _ • (hbar ^ _ * (_ • (freeLetters p L).realize (wickJet p T P)))
  rw [h.jet_move p hd, map_smul, Letters.realize_move (Within.free_super p hs) _ hf,
    h.factor p hp hη, ← mul_smul_comm]
  simp only [smul_smul]
  rw [show loops (n+1) (h.move p).val.card = loops (n+1) p.val.card by rw [hc]]
  congr 2
  have ha := edgeOrder_sq (h.edges p) (H+T)
  have hb := orientation_sq (turned π p) (H+T)
  have hc' := letterSign_sq (freeOdd p s) (h.free p)
  generalize edgeOrder (h.edges p) (H+T) = a, orientation (turned π p) (H+T) = u,
    letterSign (freeOdd p s) (h.free p) = c at *
  linear_combination (withinSign s w π * diagonal (H+T) (n+1) * wickFactor s η p) *
    (u^2*c^2 * ha + c^2 * hb + hc')

end Reindex

theorem wickBracket_reindex (h : Reindex w w' π) (hd : 0 < H+T)
    (hp : PairParity s η (H+T)) (hη : Transports π s (H+T) η η')
    (hs : Super s L) (hL : ∀ i, L'.jet (π i) = L.jet i)
    (hbar : A) (P : Jets (Fin l) H) :
    wickBracket w' (s.map π.toEmbedding) η' L' hbar T (rename (Prod.map π id) P) =
      withinSign s w π • wickBracket w s η L hbar T P := by
  rw [wickBracket, wickBracket, LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum,
    ← Equiv.sum_comp h.equiv]
  exact Finset.sum_congr rfl fun p _ => h.term p hd hp hη hs hL hbar P

end HTProof.Pairing
