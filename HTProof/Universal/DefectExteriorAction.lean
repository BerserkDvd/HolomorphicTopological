module

public import HTProof.Universal.DefectInsertion
public import HTProof.Universal.DefectSpecimen

/-!
# The exterior action of the local polynomial

Layer U, for section 7 of `SPEC.md`, U8(d). The polynomials in the momenta of the vertices in `C`
act on the exterior test of a graph (`exteriorAction`). A test form with compact support, which
represents the integral over the positions of the other vertices, has the same action
(`exterior_probe`). It also computes the insertion of `C` into the graph (`insertion_of_probe`). So
the choice of this test form is absent from the final expression.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ) (O : Orbit (innerMarks D C) h t r s W) (μ : Measure W)

/-- The action of a polynomial in the momenta of the vertices in `C` on the exterior test. -/
def exteriorAction : Module.Dual ℂ (Momenta C.card h r) :=
  placedAction D C (exteriorScalar D G C u a y τ) O μ

/-- The integral of the exterior test over the positions of the spectators has a representative with
compact support in one position, on which the polynomials act as on the exterior test. -/
theorem exterior_probe [FiniteDimensional ℝ W] [BorelSpace W] [μ.IsAddHaarMeasure]
    (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    (b : Grassmann (PosDir C.card (h+r) (t+s))) :
    ∃ (B : Probe C.card h t r s) (g : Positions C.card (h+r) (t+s) → ℂ),
      Representative (innerMarks D C) (smear D G C u a y τ) b B ∧
      (∀ x, B.a x = g x • b) ∧ BoundedDerivs g ∧
      ∀ P ∈ allowedSpan (innerMarks D C) h r,
        orbitAction D C O μ g P = exteriorAction D G C u a y τ O μ P :=
  placed_probe D μ (exteriorScalar_decays D G C u a y τ ha ht) hg O b

namespace Diagram
variable (d : Diagram h t r s) (S : Finset (Fin d.n))

/-- **The insertion of a tight set `S`**, at positive times of the edges outside `S`, is a multiple
of the local operator of the graph induced on `S`, applied to a test form `B` which represents the
integral over the positions of the other vertices. -/
theorem insertion_of_probe (hc : 0 < r+s) (ht : tau d.D d.G S h t r s = 0)
    (hn : S.Nonempty) (hg : (d.G.induced S).Connected)
    (τ : ↥(d.G.edgeSet S)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i)
    {b : Grassmann (PosDir S.card (h+r) (t+s))}
    {y : Grassmann (Dir (innerMarks d.D S) (d.G.edgeSet S).card h t r s)}
    (hy : Normalized (innerMarks d.D S) (d.G.induced S) b y)
    {B : Probe S.card h t r s}
    (hB : Representative (innerMarks d.D S) (smear d.D d.G S d.q d.a y τ) b B) :
    d.insertion S τ = d.relativeFactor S *
      localValue (innerMarks d.D S) (d.G.induced S) (d.G.innerWord S d.q).get B := by
  have hh := d.fixed_of_flow S τ hτ B
    (flow_representative d.D d.G d.q S d.a d.connected d.test hy hB)
  apply tendsto_nhds_unique (d.insertion_limit hc ht hn hg τ hτ)
  exact ((probe_limit _ _ _ B hg hc).const_mul _).congr'
    (eventually_nhdsWithin_of_forall fun a ha => (hh a ha).symm)

end Diagram
end HTProof.Graph.Defect
end
