module

public import HTProof.Universal.DefectRimJet
public import HTProof.Universal.DefectRimProbe

/-!
# Two-mark insertion on orbit representatives

Layer U, for section 7 of `SPEC.md`, U7. A test form with compact support, which represents the
integral over the positions of the vertices outside a tight set `C`, computes the insertion of `C`
into the graph with a marked edge outside `C` (`insertion_of_probe`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Filter Topology
open scoped Classical
variable {h t r s : ℕ}

variable (d : Diagram h t r s) (ω : Fin (d.m+1)) (S : Finset (Fin d.n))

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
    (hB : Representative (innerMarks d.D S) (smear ω d.D d.G S d.q d.a y τ) b B) :
    insertion d ω S τ = d.relativeFactor S *
      localValue (innerMarks d.D S) (d.G.induced S) (d.G.innerWord S d.q).get B := by
  have hh := fixed_of_flow d ω S τ hτ B
    (flow_representative ω d.D d.G d.q S d.a d.connected d.test hy hB)
  apply tendsto_nhds_unique (insertion_limit d ω S hc ht hn hg τ hτ)
  exact ((probe_limit _ _ _ B hg hc).const_mul _).congr'
    (eventually_nhdsWithin_of_forall fun a ha => (hh a ha).symm)


end HTProof.Graph.Defect.Rim
end
