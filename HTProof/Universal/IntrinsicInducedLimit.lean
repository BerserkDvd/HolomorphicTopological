module

public import HTProof.Universal.DefectInducedLimit
public import HTProof.Universal.IntrinsicClusters
public import HTProof.Universal.IntrinsicOrbitFlow
public import HTProof.Universal.IntrinsicPolynomial

/-!
# The faces of a subgraph at fixed times of the other edges

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

Let `C` be a nonempty set of vertices with `τ(Γ[C]) = 0`. The edges in `C` are those which join two
vertices in `C`. Fix positive Schwinger times of the other edges. The function `Diagram.fixed` of a
scale `a` is the integral of the graph over all positions and over the upper faces of the cube
`(0, a]` of the times of the edges in `C`. The integral over the positions of the vertices outside
`C` can be replaced by a test form `b` for the induced graph, the same for all `a`
(`Diagram.fixed_probe`). So `Diagram.fixed` is a constant, `Diagram.relativeFactor`, times the sum
`probeFlux` of the upper faces of the induced graph with the test form `b`.

Let `C` be one of the proper tight sets in `Diagram.Cluster`, with vertices on the defect and in the
bulk, and let the codimension of the defect be positive. Then the limit for `a → 0` is the
contribution `localValue` of the whole induced graph, times this constant
(`Diagram.marked_insertion`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology
open scoped Classical
namespace Diagram
variable {h t r s : ℕ} (d : Diagram h t r s) (C : Finset (Fin d.n))

/-- The constant by which the faces of the graph, at fixed times of the edges outside `C`, differ
from those of the graph induced on `C`: a sign times the quotient of the normalizations of the
positions of all vertices and of the vertices in `C`, which are powers of `π`. -/
def relativeFactor :=
  ((-1 : ℂ)^d.positionDegree * (normalization d.D h r / normalization (innerMarks d.D C) h r)) *
    (-1 : ℂ)^((h+t)*C.card + (r+s)*(innerMarks d.D C)ᶜ.card)

/-- Suppose that the fluxes `flow` of the graph through the faces of the edges in `C`, at the times
`τ` of the other edges, are those of the induced graph with the test form `b`, up to the
normalizations. Then the integral over these faces at the scale `a` is `relativeFactor` times that
of the induced graph with the test form `b`. -/
theorem fixed_of_flow (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i)
    (b : Probe C.card h t r s)
    (hb : ∀ ν : Times (d.m+1), (∀ e, 0 < ν e) →
      (∀ j : ↥(d.G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (d.G.edgeSet C).card,
      flow d.D d.G d.E d.q d.a (d.G.innerEdge C i) ν =
        normalization d.D h r / normalization (innerMarks d.D C) h r *
        flow (innerMarks d.D C) (d.G.induced C) (innerSpecies d.G d.E C) (d.G.innerWord C d.q).get b.a i
          (fun l => ν (d.G.innerEdge C l))) :
    ∀ a : ℝ, 0 < a →
      d.fixed (d.G.edgeSet C) τ a = d.relativeFactor C *
        probeFlux (innerMarks d.D C) (d.G.induced C) (innerSpecies d.G d.E C) (d.G.innerWord C d.q).get b a := by
  intro a ha
  rw [probeFlux,rimFlux_mul,← mul_assoc,relativeFactor,mul_assoc _ ((-1 : ℂ)^_) ((-1 : ℂ)^_),
    ← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
  exact radial_inner (d.G.innerEdge C).toEquiv d.vector _ _ hτ
    (fun ν hp he i => (congrArg _ (hb ν hp he i)).trans (mul_assoc _ _ _).symm) ha

/-- **The integral over the positions of the other vertices is a test form for the induced graph.**
Let `τ(Γ[C]) = 0`, and fix the times `τ` of the edges outside `C`. There is a test form `b` in the
positions of the vertices in `C`, such that at every scale `a` the integral over the faces of the
edges in `C` is `relativeFactor` times that of the induced graph with `b`. -/
theorem fixed_probe (ht : tau d.D d.G d.E C h t r s = 0) (hn : C.Nonempty)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    ∃ b : Probe C.card h t r s, ∀ a : ℝ, 0 < a →
      d.fixed (d.G.edgeSet C) τ a = d.relativeFactor C *
        probeFlux (innerMarks d.D C) (d.G.induced C) (innerSpecies d.G d.E C) (d.G.innerWord C d.q).get b a := by
  obtain ⟨b,hb⟩ := compact_flow d.D d.G d.E d.q C d.a d.allowed d.connected d.test ht hn τ hτ
  exact ⟨b,d.fixed_of_flow C τ hτ b hb⟩

variable {C : Finset (Fin d.n)}

/-- Let `C` be a proper tight set as in `Cluster`, with vertices on the defect and in the bulk. Then
the integral over the faces of the edges in `C`, at fixed times of the other edges, has a limit for
`a → 0`. It is `relativeFactor` times the functional `localValue` of the induced graph at a test
form `b`. This functional is a finite linear combination of integrals over the defect of holomorphic
derivatives of the coefficients of the test form, with all vertices at the same point
(`jetSpan`). -/
theorem marked_insertion (hc : 0 < r+s) (ha : d.Cluster C) (hm : (C ∩ d.D).Nonempty)
    (hu : (innerMarks d.D C)ᶜ.Nonempty)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    let M := innerMarks d.D C
    let F := localValue M (d.G.induced C) (innerSpecies d.G d.E C) (d.G.innerWord C d.q).get
      (h := h) (t := t) (r := r) (s := s)
    F ∈ jetSpan M h t r s ∧ ∃ b : Probe C.card h t r s,
      Tendsto (d.fixed (d.G.edgeSet C) τ) (𝓝[>] 0) (𝓝 (d.relativeFactor C * F b)) := by
  obtain ⟨b,hb⟩ := d.fixed_probe C ha.tight (hm.mono Finset.inter_subset_left) τ hτ
  obtain ⟨hl,ht⟩ := local_marked _ _ _ (d.G.innerWord C d.q).get (h := h) (t := t)
    (r := r) (s := s) (d.cluster_inner hc ha).1 (innerMarks_nonempty.mpr hm) hu
      (inner_allowed d.D d.G d.E C d.allowed) hc
  exact ⟨hl,b,((ht b).const_mul _).congr' (eventually_nhdsWithin_of_forall
    fun a ha => (hb a ha).symm)⟩

end Diagram
end HTProof.Graph.Defect.Intrinsic
end
