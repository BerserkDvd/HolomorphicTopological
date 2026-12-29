module

public import HTProof.Universal.DefectSpecimen
public import HTProof.Universal.IntrinsicObserved

/-!
# Polynomials in the momenta acting on the integral over the other vertices

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7), for a graph whose edges in `E`
have propagators along the defect. Let `C` be a set of vertices. The polynomials in the momenta of
the vertices in `C` act on the function `exteriorScalar` of `IntrinsicSmear.lean`
(`exteriorAction`). The integral of this function over the positions of the other vertices is
represented by a test form, on which the polynomials act in the same way (`exterior_probe`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (C : Finset (Fin n)) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ) (O : Orbit (innerMarks D C) h t r s W) (μ : Measure W)

/-- The action of a polynomial in the momenta of the vertices in `C` on the function
`exteriorScalar`. -/
def exteriorAction : Module.Dual ℂ (Momenta C.card h r) :=
  placedAction D C (exteriorScalar D G E C u a y τ) O μ

/-- **The integral of `exteriorScalar` over the positions of the vertices which are not in `C`** is
represented by a test form `B`. It is a function with bounded derivatives times a constant form `b`,
and the polynomials in the momenta act on it as on `exteriorScalar`. -/
theorem exterior_probe [FiniteDimensional ℝ W] [BorelSpace W] [μ.IsAddHaarMeasure]
    (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    (b : Grassmann (PosDir C.card (h+r) (t+s))) :
    ∃ (B : Probe C.card h t r s) (g : Positions C.card (h+r) (t+s) → ℂ),
      Representative (innerMarks D C) (smear D G E C u a y τ) b B ∧
      (∀ x, B.a x = g x • b) ∧ BoundedDerivs g ∧
      ∀ P ∈ allowedSpan (innerMarks D C) h r,
        orbitAction D C O μ g P = exteriorAction D G E C u a y τ O μ P :=
  placed_probe D μ (exteriorScalar_decays D G E C u a y τ ha ht) hg O b

end HTProof.Graph.Defect.Intrinsic
end
