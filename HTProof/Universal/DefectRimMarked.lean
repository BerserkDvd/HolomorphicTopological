module

public import HTProof.Universal.DefectRimAction

/-!
# The two kinds of induced vertices

Section 7, U7. A marked cluster uses the tangential root orbit. A bulk
cluster retains its full translation orbit.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ}
section
variable (d : Diagram h t r s) (ω : Fin (d.m+1)) (C : Finset (Fin d.n))
  (hc : 0 < r+s) (ht : tau d.D d.G C h t r s = 0)
  (hg : (d.G.induced C).Connected) {v : Fin C.card} (hv : v ∈ innerMarks d.D C)

theorem insertion_marked
    (y : Grassmann (Dir (innerMarks d.D C) (d.G.edgeSet C).card h t r s))
    (hy : Normalized (innerMarks d.D C) (d.G.induced C) (rootVolume v h t r s) y)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) (ht : tau d.D d.G C h t r s = 0) :
    insertion d ω C τ = d.relativeFactor C *
      exteriorAction ω d.D d.G C d.q d.a y τ (markedOrbit h t r s hv) volume
        (mixedPoly (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get
          t hg ⟨v,hv⟩ hc) := by
  obtain ⟨B,g,hr,hB,_,hp⟩ := exterior_probe ω d.D d.G C d.q d.a y τ
    (markedOrbit h t r s hv) volume d.connected d.test hτ (rootVolume v h t r s)
  have hn : C.Nonempty := Finset.card_pos.mp (Nat.zero_le v.val |>.trans_lt v.isLt)
  rw [insertion_of_probe d ω C hc ht hn hg τ hτ hy hr,local_polynomial _ _ _ hg ⟨v,hv⟩ hc,
    scalar_orbit hv B g hB,hp _ (poly_allowed _ _ _ hg ⟨v,hv⟩ hc)]


end
section
variable (d : Diagram h t r s) (ω : Fin (d.m+1)) (C : Finset (Fin d.n)) (hc : 0 < r+s)
  (ht : tau d.D d.G C h t r s = 0) (hn : C.Nonempty)
  (hg : (d.G.induced C).Connected) (hd : innerMarks d.D C = emptySet C.card)

include hc ht hn hg hd

theorem insertion_bulk
    (O : Orbit (innerMarks d.D C) h t r s (Space (h+r) (t+s))) (ho : ∀ z, O.e z = z)
    (b : Grassmann (PosDir C.card (h+r) (t+s)))
    (y : Grassmann (Dir (innerMarks d.D C) (d.G.edgeSet C).card h t r s))
    (hy : Normalized (innerMarks d.D C) (d.G.induced C) b y)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    insertion d ω C τ = d.relativeFactor C * (bulkMass b *
      exteriorAction ω d.D d.G C d.q d.a y τ O volume
        (bulkPoly (d.G.induced C) (t+s) (d.G.innerWord C d.q))) := by
  obtain ⟨B,g,hr,hB,hf,hp⟩ := exterior_probe ω d.D d.G C d.q d.a y τ O volume
    d.connected d.test hτ b
  have ha (P : Momenta C.card h r) : P ∈ allowedSpan (innerMarks d.D C) h r := by
    rw [hd]
    exact allowed_empty P
  rw [insertion_of_probe d ω C hc ht hn hg τ hτ hy hr,← hp _ (ha _),← bulk_orbit O ho]
  congr 1
  rw [hd,local_bulkAction _ _ B hg hc hf hB]

end

end HTProof.Graph.Defect.Rim
end
