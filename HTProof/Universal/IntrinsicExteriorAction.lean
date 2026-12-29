module

public import HTProof.Universal.IntrinsicInsertion

/-!
# Insertions of a graph with edges on the defect, from a test form

Layer U, for section 7 of `SPEC.md`, U8(d). A test form with compact support, which represents the
integral over the positions of the vertices outside a tight set `C`, computes the insertion of `C`
into the graph (`insertion_of_probe`), also if some edges have propagators along the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology
open scoped Classical
variable {h t r s : ℕ}

namespace Diagram
variable (d : Diagram h t r s) (S : Finset (Fin d.n))

/-- **The insertion of a tight set `S`**, at positive times of the edges outside `S`, is a multiple
of the local operator of the graph induced on `S`, applied to a test form `B` which represents the
integral over the positions of the other vertices. -/
theorem insertion_of_probe (hp₀ : 0 < h+t) (hc : 0 < r+s) (ht : tau d.D d.G d.E S h t r s = 0)
    (hn : S.Nonempty) (hg : (d.G.induced S).Connected)
    (τ : ↥(d.G.edgeSet S)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i)
    {b : Grassmann (PosDir S.card (h+r) (t+s))}
    {y : Grassmann (Dir (innerMarks d.D S) (d.G.edgeSet S).card h t r s)}
    (hy : Normalized (innerMarks d.D S) (d.G.induced S) (innerSpecies d.G d.E S) b y)
    {B : Probe S.card h t r s}
    (hB : Representative (innerMarks d.D S) (smear d.D d.G d.E S d.q d.a y τ) b B) :
    d.insertion S τ = d.relativeFactor S *
      localValue (innerMarks d.D S) (d.G.induced S) (innerSpecies d.G d.E S)
        (d.G.innerWord S d.q).get B := by
  have hh := d.fixed_of_flow S τ hτ B
    (flow_representative d.D d.G d.E d.q S d.a d.allowed d.connected d.test hy hB)
  apply tendsto_nhds_unique (d.insertion_limit hp₀ hc ht hn hg τ hτ)
  exact ((probe_limit _ B hg (inner_allowed d.D d.G d.E S d.allowed) hp₀ hc).const_mul _).congr'
    (eventually_nhdsWithin_of_forall fun a ha => (hh a ha).symm)

end Diagram
end HTProof.Graph.Defect.Intrinsic
end
