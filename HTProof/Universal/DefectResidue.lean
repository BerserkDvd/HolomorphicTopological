module

public import HTProof.Universal.DefectWeak
public import HTProof.Universal.DefectClusters

/-!
# The lower faces at a fixed scale as a sum over sets of vertices

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). At a fixed scale `L` the limit
of the lower faces of a graph is the sum

  `d.anomaly L = d.collision + d.proper L`   (`Diagram.anomaly_eq`).

The first term belongs to the collision of all vertices. The second is the sum of the terms
`residue` over the sets `C` in `clusters`. If the product of the restricted propagators is not
identically zero, these are the proper sets `C` of vertices of the graph `Γ` with `τ(Γ[C]) = 0`
which consist of the ends of the edges in `C` and for which the contracted graph satisfies `τ ≥ 0`
for every set of vertices which contains an edge (`Diagram.Cluster`). Each term is a limit for
`a → 0` (`Diagram.cluster_limit`): the flux over the upper faces of the cube `(0, a]` of the
Schwinger times of the edges in `C` is integrated over the times of the other edges between `a` and
`L`. These limits exist separately for every `C`.

* `Diagram.residue_congr`: the term of `C` does not change if the test form is replaced by another
  one which has the same restriction to the defect after the differentials of the positions of the
  vertices in `C` are identified.
* `Diagram.proper_small`: the sum over the proper sets tends to zero for `L → 0`.
* `Series.anomaly_eq`, `Series.proper_limit`: the formula for the sum and the limit for `a → 0`, for
  finite linear combinations of graphs.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ}

namespace Diagram
variable (d : Diagram h t r s) {L : ℝ} {C : Finset (Fin d.n)}

/-- The flux over the upper faces of the cube `(0, a]` of the times of the edges in `C`, integrated
over the times of the other edges between `a` and `L`. -/
def clusterAt (C : Finset (Fin d.n)) (L a : ℝ) :=
  ∫ τ in window (d.G.edgeSet C) a L, d.fixed (d.G.edgeSet C) τ a

/-- The sum of the integrals `clusterAt` over the sets `C` in `clusters`. -/
def properAt (L a : ℝ) := ∑ C ∈ d.clusters, d.clusterAt C L a

/-- The sum of the terms `residue` over the sets `C` in `clusters`. It is the limit of `properAt`
for `a → 0`. -/
def proper (L : ℝ) := ∑ C ∈ d.clusters, d.residue (d.G.edgeSet C) L

/-- At fixed times of the other edges, the flux over the upper faces for the edges in `C` is the
same for two test forms which agree on the defect after the differentials of the positions of
vertices in `C` are identified by the map `ρ`. -/
theorem fixed_congr (ha : d.Cluster C) (b : Probe d.n h t r s)
    (ρ : Fin d.n → Fin d.n) (hρ : ∀ i, ρ i = i ∨ i ∈ C ∧ ρ i ∈ C)
    (hab : ∀ x, pullForm d.D (d.m+1) h t r s (partialPull ρ (d.a x)) =
      pullForm d.D (d.m+1) h t r s (partialPull ρ (b.a x)))
    {a : ℝ} (hp : 0 < a) (τ : ↥((d.G.edgeSet C)ᶜ) → ℝ) (hτ : ∀ i, 0 < τ i) :
    d.fixed (d.G.edgeSet C) τ a = (d.retest b).fixed (d.G.edgeSet C) τ a := by
  refine Finset.sum_congr rfl fun e _ => ?_
  apply setIntegral_congr_fun (measurableSet_region _ _)
  intro u hu
  have hv : ∀ i, 0 < collisionTimes e a τ u i := by
    intro i
    unfold collisionTimes
    split
    · split
      · exact hp
      · exact mul_pos hp (hu _ (Set.mem_univ _)).1
    · exact hτ _
  exact congrArg (fun z : ℂ => (a : ℂ)^((d.G.edgeSet C).card-1) *
    ((-1 : ℂ)^d.positionDegree * z))
    (flow_partial d.q hv ha.tight (List.mem_toFinset.mp e.prop) ρ hρ hab)

variable (hc : 0 < r+s)
include hc

/-- For `C` in `clusters` the integral `clusterAt` converges for `a → 0` to `residue`. -/
theorem cluster_limit (hL : 0 < L) (ha : d.Cluster C) :
    Tendsto (d.clusterAt C L) (𝓝[>] 0) (𝓝 (d.residue (d.G.edgeSet C) L)) := by
  refine (d.residue_limit hc hL (d.block_of_cluster ha)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a hp
  apply setIntegral_congr_fun (measurableSet_region _ _)
  intro τ hτ
  exact d.fixed_eq τ (fun i => lt_trans (show 0 < a from hp) (hτ i (Set.mem_univ _)).1) hp

/-- The term `residue` of `C` is the same for two test forms which agree on the defect after the
differentials of the positions of vertices in `C` are identified by the map `ρ`. -/
theorem residue_congr (hL : 0 < L) (ha : d.Cluster C) (b : Probe d.n h t r s)
    (ρ : Fin d.n → Fin d.n) (hρ : ∀ i, ρ i = i ∨ i ∈ C ∧ ρ i ∈ C)
    (hab : ∀ x, pullForm d.D (d.m+1) h t r s (partialPull ρ (d.a x)) =
      pullForm d.D (d.m+1) h t r s (partialPull ρ (b.a x))) :
    d.residue (d.G.edgeSet C) L = (d.retest b).residue (d.G.edgeSet C) L := by
  apply tendsto_nhds_unique (d.cluster_limit hc hL ha)
  refine ((d.retest b).cluster_limit hc hL (C := C)
    ⟨ha.survives,ha.proper,ha.edges,ha.support,ha.tight,ha.quotient⟩).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a hp
  symm
  apply setIntegral_congr_fun (measurableSet_region _ _)
  intro τ hτ
  exact d.fixed_congr ha b ρ hρ hab hp τ (fun i =>
    lt_trans (show 0 < a from hp) (hτ i (Set.mem_univ _)).1)

/-- The sum `properAt` over the sets in `clusters` converges for `a → 0` to `proper`. -/
theorem proper_limit (hL : 0 < L) :
    Tendsto (d.properAt L) (𝓝[>] 0) (𝓝 (d.proper L)) :=
  tendsto_finsetSum d.clusters fun _ h => d.cluster_limit hc hL (d.mem_clusters.mp h)

/-- **The limit of the lower faces at the scale `L`** is the term of the whole graph plus the sum
over the proper sets of vertices in `clusters`. -/
theorem anomaly_eq (hL : 0 < L) : d.anomaly L = d.collision + d.proper L := by
  rw [d.anomaly_residues hc hL,d.sum_clusters]
  rfl

/-- The sum `proper` over the proper sets of vertices tends to zero for `L → 0`. -/
theorem proper_small : Tendsto d.proper (𝓝[>] 0) (𝓝 0) := by
  have h := (d.collapse hc).sub_const d.collision
  rw [sub_self] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)
  rw [d.anomaly_eq hc hL,add_sub_cancel_left]

end Diagram
namespace Series
variable {M : Type} [AddCommGroup M] [Module ℂ M] (x : Series h t r s M)
  {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : M →ₗ[ℂ] N)
  (hc : 0 < r+s)

/-- The linear extension of `Diagram.properAt` to finite linear combinations of graphs. -/
def properAt (L a : ℝ) : M := eval (fun d => d.properAt L a) x

/-- The linear extension of `Diagram.proper` to finite linear combinations of graphs. -/
def proper (L : ℝ) : M := eval (fun d => d.proper L) x

include hc

/-- For a finite linear combination of graphs the limit of the lower faces at the scale `L` is the
term `collision` of the whole graphs plus the term `proper` of the proper sets of vertices. -/
theorem anomaly_eq {L : ℝ} (hL : 0 < L) : x.anomaly L = x.collision + x.proper L := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [anomaly,collision,proper,he,Diagram.anomaly_eq _ hc hL,add_smul,Finset.sum_add_distrib]

/-- Let `p` be a linear map to a topological vector space. For a finite linear combination of graphs
the image of `properAt` under `p` converges for `a → 0` to that of `proper`. -/
theorem proper_limit {L : ℝ} (hL : 0 < L) :
    Tendsto (fun a => p (x.properAt L a)) (𝓝[>] 0) (𝓝 (p (x.proper L))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [properAt,proper,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.proper_limit hc hL).smul tendsto_const_nhds

end Series
end HTProof.Graph.Defect
end
