module

public import HTProof.Uniform.DefectBracket
public import HTProof.Uniform.Spectators
public import HTProof.Universal.IntrinsicEdge

/-!
# Spectators in the vector field on the defect

Layer F, for statements M4 (b) and M6 of `SPEC.md`, section 8. For a tight graph with several vertices on the defect
the bound for the number of the words with letters in pairs can fail for a vertex in the bulk (`exists_bulk_vertex` in
`Spectators.lean`). If the defect has at least two topological directions normal to it, the integrals of these graphs
are zero, because only single edges contribute (D9). So then the bound holds at all vertices for every matching with
vertices of both kinds which contributes to `η_(Y,∞)` (`activeWords_le_of_defectTerm`). For the graphs with all
vertices on the defect it is `activeWords_le` for the theory on the defect.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Defect.Intrinsic Graph Graph.Defect.Intrinsic TensorProduct
open Pairing.Operator.JetWord (owner labels)
open scoped Classical

variable {ι κ C : Type} {h t r s n : ℕ} {q : Types ι C} {q' : Types κ C} {R : Type} [Ring R] [Algebra ℂ R]
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- **Exactly one vertex on the defect for `s ≥ 2`.** Let the defect have at least two topological directions normal to
it. If a matching with vertices of both kinds contributes to the vector field on the defect, its graph is connected and
tight, and exactly one vertex is on the defect. -/
theorem single_of_defectTerm (hs : 2 ≤ s) (D : Finset (Fin (n + 1)))
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R)
    (p : Matching (owner (lists x))) (h0 : defectTerm G A D x u c p ≠ 0) : (graph p).Connected ∧
      Graph.Defect.Intrinsic.Laman D (graph p) (colors D (owner (lists x)) (labels (lists x)) p) h t r s ∧
        D.card = 1 := by
  let E := colors D (owner (lists x)) (labels (lists x)) p
  have hp : (graph p).Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D (graph p) E h t r s := by
    by_contra hp
    exact h0 (dite_eq_right hp)
  obtain ⟨hg, hk, hD, hu, hl⟩ := id hp
  by_cases hx : Eᶜ.card ≤ Dᶜ.card
  · -- a single edge
    obtain ⟨h1, h2⟩ := laman_single hg hD hu hl hx
    have h3 := Finset.card_add_card_compl D
    rw [Fintype.card_fin] at h3
    have h4 := Finset.card_pos.mpr hD
    have h5 := Finset.card_pos.mpr hu
    exact ⟨hg, hl, by omega⟩
  · -- the integral is zero
    refine absurd ?_ h0
    have h1 (k : ℕ) (y : Fin k → Fin p.val.card × Fin (h+r)) : relativePoly D (graph p) y t s = 0 := by
      have hE : E = (graph p).edgeSet D := hl.2.1
      rw [relativePoly, ← hE, integralPoly_two hs hg hD hu (not_le.mp hx), smul_zero]
    have h2 (Q) : contraction (r := r) (h := h) D (freeOwner p) (graph p) t s Q = 0 := by
      rw [contraction]
      exact Finset.sum_eq_zero fun m _ => by rw [h1, map_zero, mul_zero, smul_zero]
    refine (dite_eq_left hp).trans ?_
    rw [h2, map_zero, zero_tmul, smul_zero]

/-- **M4 (b) with a defect for `s ≥ 2`.** Let the defect have at least two topological directions normal to it. If a
matching with vertices of both kinds contributes to the vector field on the defect, at most `genus + 1` words of each
vertex have letters in pairs, also for the vertices in the bulk. For the graphs with all vertices on the defect this is
`activeWords_le` for the theory on the defect. -/
theorem activeWords_le_of_defectTerm (hs : 2 ≤ s) (D : Finset (Fin (n + 1)))
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R)
    (p : Matching (owner (lists x))) (h0 : defectTerm G A D x u c p ≠ 0) (v : Fin (n + 1)) :
    activeWords p (nextAll x) v ≤ genus p (nextAll x) + 1 :=
  let ⟨hg, hl, hd⟩ := single_of_defectTerm hs D x u c p h0
  activeWords_nextAll_le_single x hg hl hd v

end HTProof.Uniform
end
