module

public import HTProof.Universal.IntrinsicWindow
public import HTProof.Universal.DefectCuts

/-!
# The sum over the proper subsets of vertices with a connected induced graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The set `connectedCuts`
consists of the proper subsets `C` of the vertices of a graph with a connected induced graph `G[C]`.
It contains the sets which contribute to the anomaly (`cuts_include`), but its definition involves
neither the exponents `τ` nor the contracted graph `G(C)`. This is used in the sums over all graphs,
where `G[C]` and `G(C)` vary independently.

* `cutSum`: the sum over these `C` of the flux near the face of `G[C]`, at the scale `a` of the
  times of `G[C]` and with the other times in `(c,L]`. For `a → 0` it tends to `traces`
  (`cutSum_limit`).
* `traces_limit`: for `c → 0` these limits tend to the contribution `proper` of the proper subgraphs
  to the anomaly at the scale `L`.

The defect has positive dimension and is smaller than the bulk. The statements in the namespace
`Series` are for finite sums of graphs with coefficients in a vector space.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology BoxTrace
open scoped Classical

variable {h t r s : ℕ}

namespace Diagram
variable (d : Diagram h t r s) {L c : ℝ} {C : Finset (Fin d.n)}

/-- The proper subsets of the vertices with a connected induced graph. -/
def connectedCuts := (Finset.univ.erase Finset.univ).filter (fun C => (d.G.induced C).Connected)

/-- The elements of `connectedCuts` are the proper subsets of the vertices with a connected induced
graph. -/
theorem mem_cuts : C ∈ d.connectedCuts ↔ C ≠ Finset.univ ∧ (d.G.induced C).Connected := by simp [connectedCuts]

/-- The sets of vertices in `clusters`, which contribute to the anomaly, have a connected induced
graph. -/
theorem cuts_include (hc : 0 < r+s) : d.clusters ⊆ d.connectedCuts := by
  intro C h
  have ha := d.mem_clusters.mp h
  exact d.mem_cuts.mpr ⟨ha.proper,(d.cluster_inner hc ha).1⟩

/-- A proper subset `C` with a connected induced graph has the property `Cluster` if and only if the
edge set of `G[C]` is in `blocks`. -/
theorem cluster_iff (ha : C ∈ d.connectedCuts) : d.Cluster C ↔ d.G.edgeSet C ∈ d.blocks := by
  refine ⟨d.block_of_cluster,fun h => ?_⟩
  have he := ends_of_connected (d.mem_cuts.mp ha).2 (d.mem_blocks.mp h).2.2.1
  exact he ▸ (d.cluster_of_block h).1

/-- The sum over the proper subsets `C` with a connected induced graph of the flux near the face of
`G[C]`, at the scale `a` and with the other times in `(c,L]`. -/
def cutSum (L c a : ℝ) := ∑ C ∈ d.connectedCuts, d.separated (d.G.edgeSet C) L c a

/-- The sum over the proper subsets `C` with a connected induced graph of the limits for `a → 0` of
the flux near the face of `G[C]`, with the other times in `(c,L]`. -/
def traces (L c : ℝ) := ∑ C ∈ d.connectedCuts, d.traceAt (d.G.edgeSet C) L c

variable (hp₀ : 0 < h+t) (hd : 0 < r+s)
include hp₀ hd

/-- For `a → 0` the sum of the fluxes tends to `traces`. -/
theorem cutSum_limit (hc : 0 < c) (hl : c < L) :
    Tendsto (d.cutSum L c) (𝓝[>] 0) (𝓝 (d.traces L c)) :=
  tendsto_finsetSum _ fun _ h => (d.separated_trace hp₀ hd hc hl
    (d.G.edgeSet_proper d.connected (d.mem_cuts.mp h).1)).1

/-- **The limit `c → 0`** of the sum `traces` is the contribution of the proper subgraphs to the
anomaly. -/
theorem traces_limit (hL : 0 < L) : Tendsto (d.traces L) (𝓝[>] 0) (𝓝 (d.proper L)) := by
  refine (tendsto_finsetSum d.clusters fun C h => d.trace_limit hp₀ hd hL
    (d.block_of_cluster (d.mem_clusters.mp h))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hL] with c hc
  refine Finset.sum_subset (d.cuts_include hd) fun C ha hn => ?_
  exact (d.separated_trace hp₀ hd hc.1 hc.2 (d.G.edgeSet_proper d.connected (d.mem_cuts.mp ha).1)).2
    (fun h => hn (d.mem_clusters.mpr ((d.cluster_iff ha).mpr h)))

end Diagram

namespace Series
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℂ N]
  (x : Series h t r s M) (p : M →ₗ[ℂ] N) (hp₀ : 0 < h+t) (hd : 0 < r+s) {L c : ℝ}

/-- The sum `cutSum` for a finite sum of graphs with coefficients in a vector space. -/
def cutSum (L c a : ℝ) := eval (fun d => d.cutSum L c a) x

/-- The sum `traces` for a finite sum of graphs with coefficients in a vector space. -/
def traces (L c : ℝ) := eval (fun d => d.traces L c) x

include hp₀ hd

/-- The limit `a → 0` for a finite sum of graphs, for every linear map `p` of the coefficients to a
topological vector space. -/
theorem cutSum_limit (hc : 0 < c) (hl : c < L) :
    Tendsto (fun a => p (x.cutSum L c a)) (𝓝[>] 0) (𝓝 (p (x.traces L c))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [cutSum,traces,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.cutSum_limit hp₀ hd hc hl).smul tendsto_const_nhds

/-- The limit `c → 0` for a finite sum of graphs, for every linear map `p` of the coefficients to a
topological vector space. -/
theorem traces_limit (hL : 0 < L) :
    Tendsto (fun c => p (x.traces L c)) (𝓝[>] 0) (𝓝 (p (x.proper L))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [traces,proper,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.traces_limit hp₀ hd hL).smul tendsto_const_nhds

end Series
end HTProof.Graph.Defect.Intrinsic
end
