module

public import HTProof.Universal.IntrinsicClockAction
public import HTProof.Universal.IntrinsicConnected

/-!
# The limit of the lower faces for a graph with bulk edges and defect edges

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `d` be a connected graph
with vertices in the bulk and on the defect, with defect edges and with a test form (`Diagram`). The
defect has positive dimension and is smaller than the bulk. The anomaly at the scale `L`, the limit
of the integral over the lower faces for `ε → 0`, is by `anomaly_allCuts` the sum of

* the contribution `collision` of the whole graph, and
* for each proper subset `B` of the vertices the operator `cutOperator` of `B`, applied to the
  integral of the contracted graph `G(B)` over the times in `(0,L]` (`allCuts`, `contracted`).

The operator of `B` is zero unless `G[B]` is connected and `τ(G[B]) = 0`. The defect edges of `G(B)`
are those of `G` outside `G[B]`. In the proof the flux near the face of `G[B]` is integrated over
the other times in `(c,L]`, and then `c` tends to zero (`trace_contribution`). The statements in the
namespace `Series` are for finite sums of graphs with coefficients in a vector space.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))

open MeasureTheory BoxTrace Filter Topology

/-- The sum over the proper subsets `B` of the vertices of the operator `cutOperator` of `B` applied
to the integral of the contracted graph `G(B)` at the scale `L`. -/
def allCuts (G : Graph n m) (E : Finset (Fin m)) (had : E ⊆ G.edgeSet D) (h t r s : ℕ) (hc : 0 < r+s) {k : ℕ}
    (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s)) (L : ℝ) :=
  ∑ B ∈ Finset.univ.erase (Finset.univ : Finset (Fin n)),
    contracted D G E B u a L (cutOperator D G E B u t had hc)

namespace Diagram
variable (d : Diagram h t r s) (hp₀ : 0 < h+t) (hc : 0 < r+s) {B : Finset (Fin d.n)} {L : ℝ}

/-- The term of the set `B` of vertices in the sum `allCuts`. -/
def contribution (hc : 0 < r+s) (B : Finset (Fin d.n)) (L : ℝ) :=
  contracted d.D d.G d.E B d.q d.a L (cutOperator d.D d.G d.E B d.q t d.allowed hc)

include hp₀ in
/-- Let `G[B]` be connected. The limit `traceAt` of the flux near the face of `G[B]`, with the other
times in `(c,L]`, tends for `c → 0` to the term `contribution` of `B`. -/
theorem trace_contribution (hL : 0 < L) (hb : B ∈ d.connectedCuts) :
    Tendsto (d.traceAt (d.G.edgeSet B) L) (𝓝[>] 0) (𝓝 (d.contribution hc B L)) := by
  let P := cutOperator d.D d.G d.E B d.q t d.allowed hc
  let g := fun t' => fibreDual d.D d.G d.E B d.q d.a t' P
  have hn : B.Nonempty ∨ P = 0 := by
    by_cases h : B.Nonempty
    · exact Or.inl h
    · exact Or.inr (dite_eq_right (fun H => h H.2.1))
  obtain ⟨hi,he⟩ := contracted_integral d.D d.G d.E B d.q d.a d.connected d.marked d.allowed hp₀ hc
    (d.mem_cuts.mp hb).1 d.test hL P hn
  rw [contribution,← he]
  refine (tendsto_setIntegral_Icc_const hi).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hL] with c h
  rw [trace_insertion d hp₀ hc h.1 h.2 hb,← index_window (d.G.outerEdge B).toEquiv c L g]
  refine setIntegral_congr_fun (measurableSet_region _ _) fun τ hτ => ?_
  exact (d.positive_insertion B hp₀ hc hb τ (fun i => h.1.trans (hτ i (Set.mem_univ i)).1)).symm

include hp₀ in
/-- The contribution `proper` of the proper subgraphs to the anomaly is the sum `allCuts`. -/
theorem proper_allCuts (hL : 0 < L) :
    d.proper L = allCuts d.D d.G d.E d.allowed h t r s hc d.q d.a L := by
  have he := tendsto_finsetSum d.connectedCuts fun B hb => d.trace_contribution hp₀ hc hL hb
  refine (tendsto_nhds_unique (d.traces_limit hp₀ hc hL) he).trans ?_
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro B hb hn
  have hg : ¬(d.G.induced B).Connected := fun hg => hn (Finset.mem_filter.mpr ⟨hb,hg⟩)
  rw [contribution,cutOperator,dite_eq_right (fun h => hg h.2.2),map_zero]

include hp₀ in
/-- **U8(d) for a graph with bulk edges and defect edges**: the anomaly at the scale `L` is the
contribution of the whole graph plus the sum over the proper subsets of the vertices. -/
theorem anomaly_allCuts (hL : 0 < L) :
    d.anomaly L = d.collision + allCuts d.D d.G d.E d.allowed h t r s hc d.q d.a L := by
  rw [d.anomaly_eq hp₀ hc hL,d.proper_allCuts hp₀ hc hL]

end Diagram

namespace Series
variable {M : Type} [AddCommGroup M] [Module ℂ M] (x : Series h t r s M)

/-- The sum `allCuts` for a finite sum of graphs with coefficients in a vector space. -/
def contractions (hc : 0 < r+s) (L : ℝ) :=
  eval (fun d => allCuts d.D d.G d.E d.allowed h t r s hc d.q d.a L) x

/-- For a finite sum of graphs the contribution of the proper subgraphs to the anomaly is the sum
`contractions`. -/
theorem proper_allCuts (hp₀ : 0 < h+t) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L) :
    x.proper L = x.contractions hc L := by
  simp only [proper,contractions,Diagram.proper_allCuts _ hp₀ hc hL]

/-- **U8(d) for a finite sum of graphs** with bulk edges and defect edges. -/
theorem anomaly_allCuts (hp₀ : 0 < h+t) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L) :
    x.anomaly L = x.collision + x.contractions hc L := by
  rw [x.anomaly_eq hp₀ hc hL,x.proper_allCuts hp₀ hc hL]

end Series

end HTProof.Graph.Defect.Intrinsic
end
