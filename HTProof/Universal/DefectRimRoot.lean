module

public import HTProof.Universal.DefectRimMarked

/-!
# Canonical root representatives for mixed corners

Section 7, U7. Both translation orbits admit the same relative volume as
the one-mark calculation.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ} (d : Diagram h t r s) (ω : Fin (d.m+1)) (C : Finset (Fin d.n))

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
