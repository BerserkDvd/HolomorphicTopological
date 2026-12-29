module

public import HTProof.Universal.DefectClockAction

/-!
# The anomaly at a positive scale as a sum over contracted graphs

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `Γ` be a connected graph
with a vertex on the defect. Its anomaly at the scale `L > 0`, the sum of the upper faces minus the
integral for the differential of the test form, is the term of the whole graph, which is the limit
for `L → 0`, plus a sum over all proper sets `B` of vertices (`Diagram.anomaly_allCuts`):

  `d.anomaly L = d.collision + allCuts d.D d.G h t r s hc d.q d.a L`.

The term of `B` is the value of the contracted graph `Γ(B)` at the scale `L`, where the polynomial
`cutOperator` of the induced graph `Γ[B]` acts on the test form and on the shifts of the other
edges. It is zero unless `Γ[B]` is connected with `τ(Γ[B]) = 0`. So one can sum over all proper sets
`B`, and no auxiliary cutoff remains in the formula. The same holds for finite linear combinations
of graphs (`Series.anomaly_allCuts`).

In the names of the declarations a *cut* is a proper set of vertices which is contracted.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MeasureTheory BoxTrace Filter Topology

/-- The sum over all proper sets `B` of vertices of the value of the contracted graph `Γ(B)` at the
scale `L`, where the polynomial `cutOperator` of `Γ[B]` acts on the test form `a` and on the shifts
of the other edges. -/
def allCuts (G : Graph n m) (h t r s : ℕ) (hc : 0 < r+s) {k : ℕ}
    (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s)) (L : ℝ) :=
  ∑ B ∈ Finset.univ.erase (Finset.univ : Finset (Fin n)),
    contracted D G B u a L (cutOperator D G B u t hc)

namespace Diagram
variable (d : Diagram h t r s) (hc : 0 < r+s) {B : Finset (Fin d.n)} {L : ℝ}

/-- The term of the set `B` in the sum `allCuts`. -/
def contribution (hc : 0 < r+s) (B : Finset (Fin d.n)) (L : ℝ) :=
  contracted d.D d.G B d.q d.a L (cutOperator d.D d.G B d.q t hc)

/-- Let `B` be a proper set of vertices with connected `Γ[B]`. The limit in which the times of the
edges of `Γ[B]` tend to zero, with the times of the other edges in `(c, L]`, tends to the term of
`B` for `c → 0`. -/
theorem trace_contribution (hL : 0 < L) (hb : B ∈ d.cuts) :
    Tendsto (d.traceAt (d.G.edgeSet B) L) (𝓝[>] 0) (𝓝 (d.contribution hc B L)) := by
  let P := cutOperator d.D d.G B d.q t hc
  let g := fun t' => fibreDual d.D d.G B d.q d.a t' P
  have hn : B.Nonempty ∨ P = 0 := by
    by_cases h : B.Nonempty
    · exact Or.inl h
    · exact Or.inr (dite_eq_right (fun H => h H.2.1))
  obtain ⟨hi,he⟩ := contracted_integral d.D d.G B d.q d.a d.connected d.marked hc
    (d.mem_cuts.mp hb).1 d.test hL P hn
  rw [contribution,← he]
  refine (tendsto_setIntegral_Icc_const hi).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hL] with c h
  rw [trace_insertion d hc h.1 h.2 hb,← index_window (d.G.outerEdge B).toEquiv c L g]
  refine setIntegral_congr_fun (measurableSet_region _ _) fun τ hτ => ?_
  exact (d.positive_insertion B hc hb τ (fun i => h.1.trans (hτ i (Set.mem_univ i)).1)).symm

/-- The contributions of the proper subgraphs to the anomaly are the sum over all proper sets of
vertices. -/
theorem proper_allCuts (hL : 0 < L) :
    d.proper L = allCuts d.D d.G h t r s hc d.q d.a L := by
  have he := tendsto_finsetSum d.cuts fun B hb => d.trace_contribution hc hL hb
  refine (tendsto_nhds_unique (d.traces_limit hc hL) he).trans ?_
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro B hb hn
  have hg : ¬(d.G.induced B).Connected := fun hg => hn (Finset.mem_filter.mpr ⟨hb,hg⟩)
  rw [contribution,cutOperator,dite_eq_right (fun h => hg h.2.2),map_zero]

/-- **The anomaly of a graph at a positive scale** is the term of the whole graph plus the sum over
all proper sets of vertices of the values of the contracted graphs. -/
theorem anomaly_allCuts (hL : 0 < L) :
    d.anomaly L = d.collision + allCuts d.D d.G h t r s hc d.q d.a L := by
  rw [d.anomaly_eq hc hL,d.proper_allCuts hc hL]

end Diagram

namespace Series
variable {M : Type} [AddCommGroup M] [Module ℂ M] (x : Series h t r s M)

/-- The sum `allCuts` for a finite linear combination of graphs. -/
def contractions (hc : 0 < r+s) (L : ℝ) :=
  eval (fun d => allCuts d.D d.G h t r s hc d.q d.a L) x

/-- For a finite linear combination of graphs the contributions of the proper subgraphs are the sum
`contractions`. -/
theorem proper_allCuts (hc : 0 < r+s) {L : ℝ} (hL : 0 < L) :
    x.proper L = x.contractions hc L := by
  simp only [proper,contractions,Diagram.proper_allCuts _ hc hL]

/-- **The anomaly of a finite linear combination of graphs** at a positive scale is the sum of the
terms of the whole graphs plus the sum `contractions` over the contracted graphs. -/
theorem anomaly_allCuts (hc : 0 < r+s) {L : ℝ} (hL : 0 < L) :
    x.anomaly L = x.collision + x.contractions hc L := by
  rw [x.anomaly_eq hc hL,x.proper_allCuts hc hL]

end Series

end HTProof.Graph.Defect
end
