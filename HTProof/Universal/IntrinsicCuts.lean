module

public import HTProof.Universal.IntrinsicWindow
public import HTProof.Universal.DefectCuts

/-!
# Summing over two-species connected induced graphs before collision

Section 7, U8(d). The sum at positive cutoffs uses only connectedness
of the induced graph. Neither its degree nor the sparsity of the
quotient graph enters the index set. This allows the inner and outer
matchings to be summed independently.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology BoxTrace
open scoped Classical

variable {h t r s : ℕ}

namespace Diagram
variable (d : Diagram h t r s) {L c : ℝ} {C : Finset (Fin d.n)}

def connectedCuts := (Finset.univ.erase Finset.univ).filter (fun C => (d.G.induced C).Connected)

theorem mem_cuts : C ∈ d.connectedCuts ↔ C ≠ Finset.univ ∧ (d.G.induced C).Connected := by simp [connectedCuts]

theorem cuts_include (hc : 0 < r+s) : d.clusters ⊆ d.connectedCuts := by
  intro C h
  have ha := d.mem_clusters.mp h
  exact d.mem_cuts.mpr ⟨ha.proper,(d.cluster_inner hc ha).1⟩

theorem cluster_iff (ha : C ∈ d.connectedCuts) : d.Cluster C ↔ d.G.edgeSet C ∈ d.blocks := by
  refine ⟨d.block_of_cluster,fun h => ?_⟩
  have he := ends_of_connected (d.mem_cuts.mp ha).2 (d.mem_blocks.mp h).2.2.1
  exact he ▸ (d.cluster_of_block h).1

def cutSum (L c a : ℝ) := ∑ C ∈ d.connectedCuts, d.separated (d.G.edgeSet C) L c a

def traces (L c : ℝ) := ∑ C ∈ d.connectedCuts, d.traceAt (d.G.edgeSet C) L c

variable (hp₀ : 0 < h+t) (hd : 0 < r+s)
include hp₀ hd

theorem cutSum_limit (hc : 0 < c) (hl : c < L) :
    Tendsto (d.cutSum L c) (𝓝[>] 0) (𝓝 (d.traces L c)) :=
  tendsto_finsetSum _ fun _ h => (d.separated_trace hp₀ hd hc hl
    (d.G.edgeSet_proper d.connected (d.mem_cuts.mp h).1)).1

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

def cutSum (L c a : ℝ) := eval (fun d => d.cutSum L c a) x
def traces (L c : ℝ) := eval (fun d => d.traces L c) x

include hp₀ hd

theorem cutSum_limit (hc : 0 < c) (hl : c < L) :
    Tendsto (fun a => p (x.cutSum L c a)) (𝓝[>] 0) (𝓝 (p (x.traces L c))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [cutSum,traces,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.cutSum_limit hp₀ hd hc hl).smul tendsto_const_nhds

theorem traces_limit (hL : 0 < L) :
    Tendsto (fun c => p (x.traces L c)) (𝓝[>] 0) (𝓝 (p (x.proper L))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [traces,proper,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.traces_limit hp₀ hd hL).smul tendsto_const_nhds

end Series
end HTProof.Graph.Defect.Intrinsic
end
