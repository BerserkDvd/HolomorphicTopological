module

public import HTProof.Universal.DefectRimObserved
public import HTProof.Universal.DefectSpecimen

/-!
# The exterior action with a marked edge

Layer U, for section 7 of `SPEC.md`, U7. The polynomials in the momenta of the vertices in `C`
act on the exterior test with a marked edge `ω` outside `C` (`exteriorAction`). A test form with
compact support, which represents the integral over the positions of the other vertices, has the
same action (`exterior_probe`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open MeasureTheory
open scoped Classical
variable {n m h t r s k : ℕ} (ω : Fin m) (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ) (O : Orbit (innerMarks D C) h t r s W) (μ : Measure W)

/-- The action of a polynomial in the momenta of the vertices in `C` on the exterior test with the
marked edge `ω`. -/
def exteriorAction : Module.Dual ℂ (Momenta C.card h r) :=
  placedAction D C (exteriorScalar ω D G C u a y τ) O μ

/-- The integral of the exterior test over the positions of the spectators has a representative with
compact support in one position, on which the polynomials act as on the exterior test. -/
theorem exterior_probe [FiniteDimensional ℝ W] [BorelSpace W] [μ.IsAddHaarMeasure]
    (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    (b : Grassmann (PosDir C.card (h+r) (t+s))) :
    ∃ (B : Probe C.card h t r s) (g : Positions C.card (h+r) (t+s) → ℂ),
      Representative (innerMarks D C) (smear ω D G C u a y τ) b B ∧
      (∀ x, B.a x = g x • b) ∧ BoundedDerivs g ∧
      ∀ P ∈ allowedSpan (innerMarks D C) h r,
        orbitAction D C O μ g P = exteriorAction ω D G C u a y τ O μ P :=
  placed_probe D μ (exteriorScalar_decays ω D G C u a y τ ha ht) hg O b

end HTProof.Graph.Defect.Rim
end
