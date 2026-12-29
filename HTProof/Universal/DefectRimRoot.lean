module

public import HTProof.Universal.DefectRimMarked
public import HTProof.Universal.DefectRootBulk

/-!
# The contribution with a marked edge, for the standard form of the induced graph

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). The formulas of
`DefectRimMarked.lean` for the contribution `insertion` of a set `C` of vertices with `τ(Γ[C]) = 0`
contain a form `y` such that all forms `pulse` of the induced graph are multiples of it. One can
take the form `relativeVolume`, which depends only on the numbers of vertices and edges and on the
vertices on the defect. This gives `canonical_marked` for sets which contain a vertex on the defect
and `canonical_bulk` for sets in the bulk.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ} (d : Diagram h t r s) (ω : Fin (d.m+1)) (C : Finset (Fin d.n))

/-- The formula `insertion_marked` for a set `C` which contains a vertex on the defect, with the
form `relativeVolume` of the induced graph. -/
theorem canonical_marked (hc : 0 < r+s) (ht : tau d.D d.G C h t r s = 0)
    (hg : (d.G.induced C).Connected) {v : Fin C.card} (hv : v ∈ innerMarks d.D C)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    insertion d ω C τ = d.relativeFactor C *
      exteriorAction ω d.D d.G C d.q d.a
        (relativeVolume (innerMarks d.D C) (d.G.edgeSet C).card h t r s) τ
        (markedOrbit h t r s hv) volume
        (mixedPoly (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get
          t hg ⟨v,hv⟩ hc) := by
  exact insertion_marked d ω C hc hg hv _ (normalized_marked hv (by
    rwa [tau_inner,liftSet_top])) τ hτ ht

/-- The formula `insertion_bulk` for a set `C` of vertices in the bulk, with the form
`relativeVolume` of the induced graph and the volume form of the bulk at one vertex as constant test
form. -/
theorem canonical_bulk (hc : 0 < r+s) (ht : tau d.D d.G C h t r s = 0)
    (hg : (d.G.induced C).Connected) (hd : innerMarks d.D C = ∅)
    (O : Orbit (innerMarks d.D C) h t r s (Space (h+r) (t+s))) (ho : ∀ z, O.e z = z)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    insertion d ω C τ = d.relativeFactor C * (bulkMass (fullVolume O.v (h+r) (t+s)) *
      exteriorAction ω d.D d.G C d.q d.a
        (relativeVolume (innerMarks d.D C) (d.G.edgeSet C).card h t r s) τ O volume
        (bulkPoly (d.G.induced C) (t+s) (d.G.innerWord C d.q))) := by
  have hn := Finset.card_pos.mp (Nat.zero_le O.v.val |>.trans_lt O.v.isLt)
  exact insertion_bulk d ω C hc ht hn hg hd O ho _ _
    (normalized_bulk hd (by rwa [tau_inner,liftSet_top]) O.v) τ hτ


end HTProof.Graph.Defect.Rim
end
