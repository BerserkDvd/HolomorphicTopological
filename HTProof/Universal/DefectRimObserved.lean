module

public import HTProof.Universal.DefectObserved
public import HTProof.Universal.DefectRimSeparate

/-!
# Spectator integrals with two marked times

Layer U, for section 7 of `SPEC.md`, U7. The integral over the positions of the spectators as in
`DefectSmear.lean`, if in addition the differential of the time of an edge `ω` outside the set `C`
is inserted. The exterior test with this insertion decays outside `C`
(`exteriorScalar_decays`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open scoped Classical
variable {n m k h t r s : ℕ} (ω : Fin m) (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ)

/-- The value of the exterior test with the marked edge `ω` at the inner form `y`, at fixed times
`τ` of the edges outside `C`, as a function of all positions. -/
def exteriorScalar (x : Positions n (h+r) (t+s)) : ℂ :=
  externalTest ω D G C u (a x) (x,frozen (G.edgeSet C) τ) y

/-- The integral of the exterior test over the positions of the spectators, as a function of the
positions of the vertices in `C`. -/
def smear : Inside D C h t r s → ℂ :=
  overSpectators D C (exteriorScalar ω D G C u a y τ)

/-- The exterior test decays outside `C`. -/
theorem exteriorScalar_decays (ha : IsTestData a) (ht : ∀ e, 0 < τ e) :
    DecaysOutside G C (exteriorScalar ω D G C u a y τ) := by
  obtain ⟨v,c,hc,hb⟩ := external_bound ω D G C u a ha (frozen_pos ht)
  exact ⟨v,c,hc,hb y⟩

end HTProof.Graph.Defect.Rim
end
