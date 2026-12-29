module

public import HTProof.Fields.IntrinsicLambdaExchange
public import HTProof.Fields.IntrinsicPermutationWick

/-!
# Permutations of the letters at the vertices of a mixed graph

Layer F, for statement D8 of `SPEC.md`, section 7. If the letters of each word are permuted, the
edges of the graph of a matching get other numbers. Assume that the weights with the orientation `χ`
change under a new numbering of the edges by the sign for the order of propagators of the degrees
`d-1` and `p-1` (`Momentum.EdgeCovariant`). Then the contributions of the matchings change by the
sign of the permutation of the odd letters (`Momentum.matching_exchange`,
`Momentum.graph_exchange`). So the mixed terms of the vector field are graded symmetric in the
letters.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Momentum

open scoped Classical
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul

set_option maxHeartbeats 900000

variable {ι κ : Type} {n m m' l h t r s : ℕ}
variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (χ : Orientation)

/-- The weights of the graphs with vertices of both kinds, with the orientation `χ`, change under a
new numbering of the edges by the sign for the exchange of propagators, which have the degrees `d-1`
for the bulk edges and `p-1` for the defect edges. -/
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

/-- The contribution of a matching with a connected graph changes by the sign of the permutation of
the odd letters. -/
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

/-- The condition `GraphExchange` on all matchings follows from the rule for the edges. -/
theorem graph_exchange : GraphExchange G A χ n := by
  intro D hm hu l w _ a i j hij hv p hp _
  rw [← adjacentSign _ _ _ _ hij]
  exact matching_exchange G A χ hd he D hm hu a _ (Lambda.adjacent i j hij hv) p hp

end HTProof.Pairing.Defect.Intrinsic.Momentum

end
