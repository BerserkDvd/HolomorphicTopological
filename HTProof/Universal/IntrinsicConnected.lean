module

public import HTProof.Universal.IntrinsicInsertion
public import HTProof.Analysis.BoxSliceLimit

/-!
# The anomaly as a sum over all connected proper subgraphs

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a proper subset of
the vertices of a graph with defect edges, with a connected induced graph `G[C]`. The contribution
of `C` to the anomaly is given by a function of the positive times of the edges outside `G[C]`
(`insertion`). Such sets are called cuts in the names of this file.

* `insertion_zero`: this function is zero if `C` is not one of the sets `Cluster`.
* `cut_integrable`: it is integrable over the times in `(0,L]` for all these `C`.
* `anomaly_localCuts`: so the anomaly at the scale `L` is the contribution of the whole graph plus
  the sum of these integrals over all `C` (`localCuts`). The index set of the sum does not depend on
  the exponents `τ`.

The defect has positive dimension and is smaller than the bulk.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology BoxTrace
variable {h t r s : ℕ}

namespace Diagram
variable (d : Diagram h t r s) (hd : 0 < h+t) (hc : 0 < r+s)
  {C : Finset (Fin d.n)} {S : Finset (Fin (d.m+1))} {L : ℝ}

/-- The sum over the proper subsets `C` of the vertices with a connected induced graph of the
integrals of `insertion C` over the times in `(0,L]` of the edges outside `G[C]`. -/
def localCuts (L : ℝ) :=
  ∑ C ∈ d.connectedCuts, ∫ τ in BoxTrace.cube _ L, d.insertion C τ

include hd hc

/-- If a proper subset `S` of the edges is not `Maximal`, the flux near the face of `S` tends to
zero at all positive times of the other edges. -/
theorem slice_nonmaximal (hp : S ≠ Finset.univ) (hn : ¬d.Maximal S) :
    d.SliceLimit S 0 := by
  intro τ hτ
  let L := 1 + ∑ i, τ i
  have hL : 0 < L := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hτ i).le)
    unfold L
    positivity
  have hl (i) : τ i ≤ L := (Finset.single_le_sum (f := τ)
    (fun j _ => (hτ j).le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  let x := fun i => if h : i ∈ Sᶜ then τ ⟨i,h⟩ / 2 else 0
  let y := fun _ : Fin (d.m+1) => L
  have hx : zeros x = S := by
    ext i
    rw [mem_zeros]
    by_cases h : i ∈ Sᶜ
    · simp [x,Finset.mem_compl.mp h,(hτ ⟨i,h⟩).ne']
    · simp [x,show i ∈ S by simpa using h]
  have hv : Valid L x y := by
    intro i
    unfold x y
    split
    · next h => exact ⟨(half_pos (hτ ⟨i,h⟩)).le,
        (half_lt_self (hτ ⟨i,h⟩)).trans_le (hl _),le_rfl⟩
    · exact ⟨le_rfl,hL,le_rfl⟩
  refine sliced_zero (d.marked_bound hc hL) d.faces_continuous hL hv hx ?_ ?_
  · intro e he u hu
    exact d.ray_zero hd hc hL hv (hx.symm ▸ he) (hx ▸ hp) (hx ▸ hn) hu
  · intro i _
    simp only [x,y,i.prop,↓reduceDIte]
    exact ⟨half_lt_self (hτ i),hl i⟩

/-- If `G[C]` is connected and `C` is not one of the sets `Cluster`, the function `insertion C` is
zero. -/
theorem insertion_zero (ha : C ∈ d.connectedCuts) (hn : ¬d.Cluster C) : d.insertion C = 0 := by
  funext τ
  by_cases h : tau d.D d.G d.E C h t r s = 0 ∧ C.Nonempty ∧ ∀ i, 0 < τ i
  · have hp := d.G.edgeSet_proper d.connected (d.mem_cuts.mp ha).1
    have hx : ¬d.Maximal (d.G.edgeSet C) := fun hm =>
      hn ((d.cluster_iff ha).mpr (d.mem_blocks.mpr ⟨hp,hm⟩))
    exact tendsto_nhds_unique
      (d.insertion_slices hd hc h.1 h.2.1 (d.mem_cuts.mp ha).2 τ h.2.2)
      (d.slice_nonmaximal hd hc hp hx τ h.2.2)
  exact dite_eq_right h

/-- The function `insertion C` is integrable over the times in `(0,L]`, for every proper subset `C`
with a connected induced graph. -/
theorem cut_integrable (hL : 0 < L) (ha : C ∈ d.connectedCuts) :
    IntegrableOn (d.insertion C) (BoxTrace.cube _ L) := by
  by_cases hn : d.Cluster C
  · exact d.insertion_integrable hd hc hL hn
  rw [d.insertion_zero hd hc ha hn]
  exact integrableOn_zero

/-- The contribution of the proper subgraphs to the anomaly is the sum `localCuts`. -/
theorem proper_localCuts (hL : 0 < L) : d.proper L = d.localCuts L := by
  refine (Finset.sum_congr rfl (s₂ := d.clusters)
    (g := fun C => ∫ τ in BoxTrace.cube _ L, d.insertion C τ)
    (fun C h => d.residue_insertion hd hc hL (d.mem_clusters.mp h))).trans ?_
  refine Finset.sum_subset (d.cuts_include hc) fun C ha hn => ?_
  rw [d.insertion_zero hd hc ha (mt d.mem_clusters.mpr hn)]
  simp

/-- **The anomaly as a sum over connected proper subgraphs**, for one graph. -/
theorem anomaly_localCuts (hL : 0 < L) :
    d.anomaly L = d.collision + d.localCuts L := by
  rw [d.anomaly_eq hd hc hL,d.proper_localCuts hd hc hL]

end Diagram

namespace Series
variable {M : Type} [AddCommGroup M] [Module ℂ M] (x : Series h t r s M)

/-- The sum `localCuts` for a finite sum of graphs with coefficients in a vector space. -/
def localCuts (L : ℝ) := eval (fun d => d.localCuts L) x

/-- **The anomaly as a sum over connected proper subgraphs**, for a finite sum of graphs. -/
theorem anomaly_localCuts (hd : 0 < h+t) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L) :
    x.anomaly L = x.collision + x.localCuts L := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [anomaly,collision,localCuts,he,Diagram.anomaly_localCuts _ hd hc hL,
    add_smul,Finset.sum_add_distrib]

end Series
end HTProof.Graph.Defect.Intrinsic
end
