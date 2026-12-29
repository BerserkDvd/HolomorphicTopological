module

public import HTProof.Universal.DefectWindow

/-!
# Sums over the connected induced subgraphs

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The contributions of proper
subgraphs to the anomaly come from the clusters of `DefectClusters.lean`, which are defined by
conditions on `Γ[C]` and on the contracted graph. Here the sum over the clusters is replaced by the
sum over all proper sets `C` of vertices with a connected graph `Γ[C]`, called *cuts* in the names
of the declarations. Then the condition on `C` does not involve the contracted graph.

First the times of the edges of `Γ[C]` tend to zero, while the times of the other edges are in
`(c, L]` for some `c > 0`. The sum over the cuts has a limit, `Diagram.traces`
(`Diagram.cutSum_limit`). In this limit the sets which are not clusters contribute zero. For `c → 0`
it tends to `Diagram.proper L`, the contributions of the proper subgraphs to the anomaly at the
scale `L` (`Diagram.traces_limit`). The same holds for finite linear combinations of graphs.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology BoxTrace
open scoped Classical

/-- If `Γ[C]` is connected and has an edge, then every vertex of `C` is an end of an edge of
`Γ[C]`. -/
theorem ends_of_connected {n m : ℕ} {G : Graph n m} {C : Finset (Fin n)}
    (hg : (G.induced C).Connected) (hs : (G.edgeSet C).Nonempty) :
    ends G (G.edgeSet C) = C := by
  refine Finset.Subset.antisymm (ends_le.mpr (Finset.Subset.refl _)) ?_
  let P := fun i => (innerVertex C i).val ∈ ends G (G.edgeSet C)
  have he (i) : P ((G.induced C).src i) ∧ P ((G.induced C).tgt i) := by
    have h := (G.innerEdge C i).prop
    simp only [P,induced,OrderIso.apply_symm_apply]
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ h),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
  obtain ⟨e,he'⟩ := hs
  let i := (G.innerEdge C).symm ⟨e,he'⟩
  intro v hv
  obtain ⟨j,hj⟩ := (innerVertex C).surjective ⟨v,hv⟩
  suffices h : P j by simpa only [P,hj] using h
  have h := hg ((G.induced C).src i) j
  clear hj
  induction h with
  | refl => exact (he i).1
  | tail _ ha _ =>
    obtain ⟨k,hk⟩ := ha
    rcases hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (he k).2
    · exact (he k).1

variable {h t r s : ℕ}

namespace Diagram
variable (d : Diagram h t r s) {L c : ℝ} {C : Finset (Fin d.n)}

/-- The proper sets `C` of vertices for which `Γ[C]` is connected. -/
def cuts := (Finset.univ.erase Finset.univ).filter (fun C => (d.G.induced C).Connected)

/-- A set `C` of vertices belongs to `cuts` if and only if it is proper and `Γ[C]` is connected. -/
theorem mem_cuts : C ∈ d.cuts ↔ C ≠ Finset.univ ∧ (d.G.induced C).Connected := by simp [cuts]

/-- Every cluster is a cut. -/
theorem cuts_include : d.clusters ⊆ d.cuts := by
  intro C h
  have ha := d.mem_clusters.mp h
  exact d.mem_cuts.mpr ⟨ha.proper,(d.cluster_inner ha).1⟩

/-- A cut is a cluster if and only if the edges of its induced graph are a proper maximal set of
edges (`blocks`). -/
theorem cluster_iff (ha : C ∈ d.cuts) : d.Cluster C ↔ d.G.edgeSet C ∈ d.blocks := by
  refine ⟨d.block_of_cluster,fun h => ?_⟩
  have he := ends_of_connected (d.mem_cuts.mp ha).2 (d.mem_blocks.mp h).2.2.1
  exact he ▸ (d.cluster_of_block h).1

/-- The sum over the cuts `C` of the integrals over the faces where a time of `Γ[C]` is equal to `a`
and the other times of `Γ[C]` are at most `a`, with the times of the other edges in `(c, L]`. -/
def cutSum (L c a : ℝ) := ∑ C ∈ d.cuts, d.separated (d.G.edgeSet C) L c a

/-- The sum over the cuts of the limits of the integrals in `cutSum` for `a → 0`. -/
def traces (L c : ℝ) := ∑ C ∈ d.cuts, d.traceAt (d.G.edgeSet C) L c

variable (hd : 0 < r+s)
include hd

/-- The sum over the cuts has the limit `traces` for `a → 0`. -/
theorem cutSum_limit (hc : 0 < c) (hl : c < L) :
    Tendsto (d.cutSum L c) (𝓝[>] 0) (𝓝 (d.traces L c)) :=
  tendsto_finsetSum _ fun _ h => (d.separated_trace hd hc hl
    (d.G.edgeSet_proper d.connected (d.mem_cuts.mp h).1)).1

/-- **The sum over the cuts tends to the contributions of the proper subgraphs** when the lower
bound `c` for the times of the other edges tends to zero. -/
theorem traces_limit (hL : 0 < L) : Tendsto (d.traces L) (𝓝[>] 0) (𝓝 (d.proper L)) := by
  refine (tendsto_finsetSum d.clusters fun C h => d.trace_limit hd hL
    (d.block_of_cluster (d.mem_clusters.mp h))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hL] with c hc
  refine Finset.sum_subset d.cuts_include fun C ha hn => ?_
  exact (d.separated_trace hd hc.1 hc.2 (d.G.edgeSet_proper d.connected (d.mem_cuts.mp ha).1)).2
    (fun h => hn (d.mem_clusters.mpr ((d.cluster_iff ha).mpr h)))

end Diagram

namespace Series
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℂ N]
  (x : Series h t r s M) (p : M →ₗ[ℂ] N) (hd : 0 < r+s) {L c : ℝ}

/-- The sum `Diagram.cutSum` for a finite linear combination of graphs. -/
def cutSum (L c a : ℝ) := eval (fun d => d.cutSum L c a) x
/-- The sum `Diagram.traces` for a finite linear combination of graphs. -/
def traces (L c : ℝ) := eval (fun d => d.traces L c) x

include hd

/-- The sum over the cuts has the limit `traces` for `a → 0`, after any linear map `p` to a
topological vector space. -/
theorem cutSum_limit (hc : 0 < c) (hl : c < L) :
    Tendsto (fun a => p (x.cutSum L c a)) (𝓝[>] 0) (𝓝 (p (x.traces L c))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [cutSum,traces,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.cutSum_limit hd hc hl).smul tendsto_const_nhds

/-- **The sum over the cuts tends to the contributions of the proper subgraphs** also for a finite
linear combination of graphs, after any linear map `p` to a topological vector space. -/
theorem traces_limit (hL : 0 < L) :
    Tendsto (fun c => p (x.traces L c)) (𝓝[>] 0) (𝓝 (p (x.proper L))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [traces,proper,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.traces_limit hd hL).smul tendsto_const_nhds

end Series
end HTProof.Graph.Defect
end
