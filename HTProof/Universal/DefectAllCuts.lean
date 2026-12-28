module

public import HTProof.Universal.DefectClockAction

/-!
# Mixed U8(d) with the exterior cutoff removed

Section 7. Each proper connected cut gives its local differential
operator applied to the ordinary contracted graph. We may sum over every
proper vertex subset. No hierarchy of residual scales remains.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MeasureTheory BoxTrace Filter Topology

def allCuts (G : Graph n m) (h t r s : ℕ) (hc : 0 < r+s) {k : ℕ}
    (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s)) (L : ℝ) :=
  ∑ B ∈ Finset.univ.erase (Finset.univ : Finset (Fin n)),
    contracted D G B u a L (cutOperator D G B u t hc)

namespace Diagram
variable (d : Diagram h t r s) (hc : 0 < r+s) {B : Finset (Fin d.n)} {L : ℝ}

def contribution (hc : 0 < r+s) (B : Finset (Fin d.n)) (L : ℝ) :=
  contracted d.D d.G B d.q d.a L (cutOperator d.D d.G B d.q t hc)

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

theorem proper_allCuts (hL : 0 < L) :
    d.proper L = allCuts d.D d.G h t r s hc d.q d.a L := by
  have he := tendsto_finsetSum d.cuts fun B hb => d.trace_contribution hc hL hb
  refine (tendsto_nhds_unique (d.traces_limit hc hL) he).trans ?_
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro B hb hn
  have hg : ¬(d.G.induced B).Connected := fun hg => hn (Finset.mem_filter.mpr ⟨hb,hg⟩)
  rw [contribution,cutOperator,dite_eq_right (fun h => hg h.2.2),map_zero]

theorem anomaly_allCuts (hL : 0 < L) :
    d.anomaly L = d.collision + allCuts d.D d.G h t r s hc d.q d.a L := by
  rw [d.anomaly_eq hc hL,d.proper_allCuts hc hL]

end Diagram

namespace Series
variable {M : Type} [AddCommGroup M] [Module ℂ M] (x : Series h t r s M)

def contractions (hc : 0 < r+s) (L : ℝ) :=
  eval (fun d => allCuts d.D d.G h t r s hc d.q d.a L) x

theorem proper_allCuts (hc : 0 < r+s) {L : ℝ} (hL : 0 < L) :
    x.proper L = x.contractions hc L := by
  simp only [proper,contractions,Diagram.proper_allCuts _ hc hL]

theorem anomaly_allCuts (hc : 0 < r+s) {L : ℝ} (hL : 0 < L) :
    x.anomaly L = x.collision + x.contractions hc L := by
  rw [x.anomaly_eq hc hL,x.proper_allCuts hc hL]

end Series

end HTProof.Graph.Defect
end
