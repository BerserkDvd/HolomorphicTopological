module

public import HTProof.Fields.IntrinsicEvaluation
public import HTProof.Fields.IntrinsicVolumePhase

/-!
# Proper subsets of vertices and pairs of matchings

Layer F, for statement D8 of `SPEC.md`, section 7. At a positive scale the anomaly of a graph `Γ`
with bulk and defect vertices is the contribution of the whole graph plus a sum over the proper
subsets `C` of its vertices, which is computed by `evaluate`. The term of `C` is the amplitude of
the contracted graph `Γ(C)` with the polynomial of `Γ[C]` inserted at the new vertex. It is zero
unless `Γ[C]` is connected and has an edge and `τ(Γ[C]) = 0`.

This file takes the sum over the matchings of the letters of given words (`matching_cuts`). For a
fixed `C` a matching of all letters is the same as a pair of matchings: one of letters at the
vertices in `C`, and one of the letters which remain, between different vertices of the contracted
graph. The signs of the graphs are those of `faceOrientation`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Graph.Defect.Intrinsic Operator JetWord TensorProduct Koszul
open scoped Classical
variable {n m h t r s k : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (D C : Finset (Fin (n+1))) (hc : 0 < r+s)
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (z : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ)
  (c : Fin (n+1) → R) (L : ℝ)

/-- The amplitude of the graph of the matching `p` after the contraction of the vertices in `C` to
one vertex, with the polynomial of the graph on `C` inserted at this vertex. It is a linear function
of the coefficient. The signs and the Wick factor are not included. -/
def matchingMap (p : Matching (JetWord.owner z)) : R →ₗ[ℂ] Response σ R :=
  let y := JetWord.labels z
  jetMap φ D C (graph p) (colors D (JetWord.owner z) y p) (allowed D _ y p) hc L
    (y ∘ freeLabel p) (freeOwner p) (differences _ _ _ (arrange p (tensorJets (jets z))))

/-- The term of the subset `C` of vertices for the matching `p`: the amplitude `matchingMap` with
the sign `faceOrientation` of the graph, the sign `insertionOrientation` of the contraction, the
Wick factor, the power of `ℏ` for the loops and the product of the coefficients. It is zero if `τ`
of the graph on `C` is not zero. -/
def tightTerm (p : Matching (JetWord.owner z)) : Response σ R :=
  let w := JetWord.owner z
  let a := JetWord.labels z
  let E := colors D w a p
  let S := oddPlaces (Sum.elim G.odd A.odd) a
  if Graph.Defect.Intrinsic.tau D (graph p) E C h t r s = 0 then
    matchingMap D C hc G A φ z L p
      ((sign D E 1 h t r s * insertionOrientation D (graph p) E C h t r s *
          wickFactor S (pair G A D w a) p) •
        (ℏ ^ loops (n+1) p.val.card * collect (degree (Sum.elim G.odd A.odd) ∘ z) u c Finset.univ))
  else 0

variable (hd : D.Nonempty) (hu : Dᶜ.Nonempty)

/-- The contributions of the proper subsets of vertices to the anomaly for one matching. -/
theorem term_cuts (p : Matching (JetWord.owner z)) :
    evaluate hc L (term D hd hu G A φ (faceOrientation h t r s) ℏ z u c p) =
      ∑ B ∈ Finset.univ.erase Finset.univ,
        if active B (graph p) ∧ 0 < (unused p).card then
          tightTerm D B hc G A φ ℏ z u c L p else 0 := by
  unfold term
  split
  · rename_i hp
    rw [map_smul,jet_contractions,Finset.smul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    unfold tightTerm
    dsimp only [faceOrientation,matchingMap]
    by_cases ha : active B (graph p)
    · simp only [ha,hp.2,true_and,↓reduceIte]
      split
      · rw [← map_smul,smul_smul,mul_right_comm]
      · rw [smul_zero]
    · simp [ha]
  · rename_i hp
    have hz (B : Finset (Fin (n+1))) : ¬ (active B (graph p) ∧ 0 < (unused p).card) :=
      fun h => hp ⟨h.1.1,h.2⟩
    simp only [hz,↓reduceIte,map_zero,Finset.sum_const_zero]

/-- The contributions of the subset `C` of vertices for all matchings, as a sum over pairs of
matchings. The first one, `x`, pairs letters at the vertices in `C`. Its graph is connected and has
an edge. The second one, `y`, pairs letters which remain. Its graph is connected too, and at least
one letter is left. -/
def nestedCut : Response σ R :=
  ∑ x : Inside (JetWord.owner z) C, if firstActive C x then
    ∑ y : Next C x.val, if (graph y).Connected ∧ 0 < (unused y).card then
      tightTerm D C hc G A φ ℏ z u c L (joined C x y) else 0 else 0

/-- **The contributions of the proper subsets of vertices for all matchings** are a sum over the
subsets `B` and over pairs of matchings. -/
theorem matching_cuts :
    evaluate hc L (∑ p, term D hd hu G A φ (faceOrientation h t r s) ℏ z u c p) =
      ∑ B ∈ Finset.univ.erase Finset.univ, nestedCut D B hc G A φ ℏ z u c L := by
  rw [map_sum]
  simp_rw [term_cuts]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun B _ => joined_sum B (tightTerm D B hc G A φ ℏ z u c L)

end HTProof.Pairing.Defect.Intrinsic
end
