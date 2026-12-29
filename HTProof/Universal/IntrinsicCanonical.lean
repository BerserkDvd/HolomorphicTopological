module

public import HTProof.Universal.IntrinsicExteriorAction
public import HTProof.Universal.IntrinsicMarkedPoly
public import HTProof.Universal.IntrinsicRoot
public import HTProof.Universal.IntrinsicSpecimen

/-!
# The contribution of a subgraph as an action on the exterior test form

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph with defect edges, with a connected induced graph `G[C]` and `τ(G[C]) = 0`. Fix positive
times of the edges outside `G[C]`. The test form times the propagators of these edges is called the
exterior test form. At the volume form `relativeVolume` of the relative positions and the times of
`G[C]` it gives a function of all positions. The contribution of `C` to the limit of the lower faces
(`insertion`) is the action of a polynomial in the momenta of the vertices in `C` on this function
(`exteriorAction`).

* `canonical_marked`: if a vertex of `C` is on the defect, the polynomial is `markedPoly`, and the
  vertices of `C` meet at a point of the defect. This includes the case that all vertices of `C` are
  on the defect.
* `canonical_bulk`: if all vertices of `C` are in the bulk, the polynomial is `bulkPoly`, and they
  meet at a point of the bulk.

The defect has positive dimension and is smaller than the bulk.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology

/-- A graph without vertices on the defect has no defect edges, so its contribution is the one which
is defined for graphs without defect edges. -/
theorem local_empty {n m k h t r s : ℕ} {D : Finset (Fin n)} {E : Finset (Fin m)}
    {G : Graph n m} (u : Fin k → Fin m × Fin (h+r)) (a : Probe n h t r s)
    (hd : D = ∅) (had : E ⊆ G.edgeSet D) (hg : G.Connected) (hp₀ : 0 < h+t) (hc : 0 < r+s) :
    localValue D G E u a = Defect.localValue D G u a := by
  have he := no_edges hd had
  subst E
  exact tendsto_nhds_unique (probe_limit u a hg had hp₀ hc)
    ((Defect.probe_limit D G u a hg hc).congr'
      (eventually_nhdsWithin_of_forall fun _ hL => (probe_empty u a hL).symm))

namespace Diagram
variable {h t r s : ℕ} (d : Diagram h t r s) (C : Finset (Fin d.n))

/-- **The contribution of a set `C` with a vertex on the defect** is the action of `markedPoly` on
the exterior test form, up to the factor `relativeFactor`. -/
theorem canonical_marked (hp₀ : 0 < h+t) (hc : 0 < r+s) (ht : tau d.D d.G d.E C h t r s = 0)
    (hg : (d.G.induced C).Connected) {v : Fin C.card} (hv : v ∈ innerMarks d.D C)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    d.insertion C τ = d.relativeFactor C *
      exteriorAction d.D d.G d.E C d.q d.a
        (relativeVolume (innerMarks d.D C) (d.G.edgeSet C).card h t r s) τ
        (markedOrbit h t r s hv) volume
        (markedPoly (innerMarks d.D C) (d.G.induced C) (innerSpecies d.G d.E C) (d.G.innerWord C d.q)
          t hg ⟨v,hv⟩ (inner_allowed d.D d.G d.E C d.allowed) hc) := by
  let y := relativeVolume (innerMarks d.D C) (d.G.edgeSet C).card h t r s
  have hn : C.Nonempty := Finset.card_pos.mp (Nat.zero_le v.val |>.trans_lt v.isLt)
  have hi : tau (innerMarks d.D C) (d.G.induced C) (innerSpecies d.G d.E C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,liftSet_top]
  have he := inner_allowed d.D d.G d.E C d.allowed
  obtain ⟨B,g,hr,hB,_,hp⟩ := exterior_probe d.D d.G d.E C d.q d.a y τ
    (markedOrbit h t r s hv) volume d.connected d.test hτ (rootVolume v h t r s)
  rw [d.insertion_of_probe C hp₀ hc ht hn hg τ hτ (normalized_marked hv hi) hr,
    marked_polynomial _ _ _ (d.G.innerWord C d.q) hg ⟨v,hv⟩ he hc hp₀ hi,
    scalar_orbit hv B g hB,hp _ (marked_allowed _ _ _ _ hg ⟨v,hv⟩ he hc)]

/-- **The contribution of a set `C` of vertices in the bulk** is the action of the polynomial
`bulkPoly` of a graph in the bulk on the exterior test form, up to the constant factors
`relativeFactor` and `bulkMass`. -/
theorem canonical_bulk (hp₀ : 0 < h+t) (hc : 0 < r+s) (ht : tau d.D d.G d.E C h t r s = 0)
    (hg : (d.G.induced C).Connected) (hd : innerMarks d.D C = ∅)
    (O : Orbit (innerMarks d.D C) h t r s (Space (h+r) (t+s))) (ho : ∀ z, O.e z = z)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    d.insertion C τ = d.relativeFactor C * (bulkMass (fullVolume O.v (h+r) (t+s)) *
      exteriorAction d.D d.G d.E C d.q d.a
        (relativeVolume (innerMarks d.D C) (d.G.edgeSet C).card h t r s) τ O volume
        (bulkPoly (d.G.induced C) (t+s) (d.G.innerWord C d.q))) := by
  have hn := Finset.card_pos.mp (Nat.zero_le O.v.val |>.trans_lt O.v.isLt)

  let y := relativeVolume (innerMarks d.D C) (d.G.edgeSet C).card h t r s
  have hi : tau (innerMarks d.D C) (d.G.induced C) (innerSpecies d.G d.E C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,liftSet_top]
  have he := inner_allowed d.D d.G d.E C d.allowed
  obtain ⟨B,g,hr,hB,hf,hp⟩ := exterior_probe d.D d.G d.E C d.q d.a y τ O volume
    d.connected d.test hτ (fullVolume O.v (h+r) (t+s))
  have ha (P : Momenta C.card h r) : P ∈ allowedSpan (innerMarks d.D C) h r := by
    rw [hd]
    exact allowed_empty P
  rw [d.insertion_of_probe C hp₀ hc ht hn hg τ hτ (normalized_bulk hd he hi O.v) hr,
    local_empty _ _ hd he hg hp₀ hc,← hp _ (ha _),← bulk_orbit O ho]
  congr 1
  conv_lhs => rw [hd]
  exact local_bulkAction _ _ B hg hc hf hB

end Diagram
end HTProof.Graph.Defect.Intrinsic
end
