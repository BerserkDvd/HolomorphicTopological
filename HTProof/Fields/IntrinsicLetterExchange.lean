module

public import HTProof.Fields.IntrinsicPermutationWick

/-!
# Exchange of two letters in the mixed terms: the condition on the integrals

Layer F, section 7 of `SPEC.md`. If the integrals of the graphs change by the right sign under a
permutation of the edges, the mixed terms of the vector field change by the Koszul sign if two
neighbouring letters of a word are exchanged.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Momentum

open scoped Classical
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul

set_option maxHeartbeats 900000

variable {ι κ : Type} {n m m' l h t r s : ℕ}
variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (χ : Orientation)

/-- Transport of the oriented collision under a renumbering of edges.
The exponent at an inversion is the product of the two suspended degrees. -/
def EdgeCovariant (χ : Orientation) (h t r s n : ℕ) : Prop :=
  ∀ (D : Finset (Fin (n+1))), D.Nonempty → Dᶜ.Nonempty →
    ∀ {m m' : ℕ} (B : Graph (n+1) m) (E : Finset (Fin m))
      (F : Graph (n+1) m') (J : Finset (Fin m')) (e : Fin m ≃ Fin m'),
      B.Connected → E ⊆ B.edgeSet D →
      (∀ i, F.src (e i) = B.src i) → (∀ i, F.tgt (e i) = B.tgt i) →
      (∀ i, e i ∈ J ↔ i ∈ E) →
      EdgeTest h t r s D B E F J e ∅ (χ D B E) (suspendedOrder E e h t r s * χ D F J)

variable (hd : 0 < h+t) (he : EdgeCovariant χ h t r s n)
include hd he

theorem matching_exchange (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty)
    (a : Fin l → ι ⊕ κ) {w : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}
    (u : Reindex w w π) (hv : Within w π) (p : Matching w) (hp : (graph p).Connected) :
    MatchingTest D G A χ a u p (letterSign (oddPlaces (Sum.elim G.odd A.odd) a) π) := by
  have ht := he D hm hu (graph p) (colors D w a p) (graph (u.move p))
    (colors D w (a ∘ π.symm) (u.move p)) (u.edges p) hp (allowed D w a p)
    (fun i => by rw [u.move_src,turned_empty p hv]; simp [orient])
    (fun i => by rw [u.move_tgt,turned_empty p hv]; simp [orient])
    (colors_move D a u p hv)
  intro q b
  specialize ht q b
  rw [scalar,scalar,colored_wick_move G A D a u p hv hd]
  linear_combination
    (freeSign G A a u p * letterSign (oddPlaces (Sum.elim G.odd A.odd) a) π *
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p) * ht

theorem graph_exchange : GraphExchange G A χ n := by
  intro D hm hu l w _ a i j hij hv p hp _
  rw [← adjacentSign _ _ _ _ hij]
  exact matching_exchange G A χ hd he D hm hu a _ (Lambda.adjacent i j hij hv) p hp

end HTProof.Pairing.Defect.Intrinsic.Momentum

end
