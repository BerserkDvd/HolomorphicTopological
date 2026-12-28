module

public import HTProof.Universal.IntrinsicWeak
public import HTProof.Universal.IntrinsicClusters

/-!
# The fixed-scale anomaly as an unconditional sum over proper mixed clusters

Section 7, U8(d). A cluster contribution is the limit of the actual
rescaled face sum on the window where all exterior times are larger.
These limits exist separately. The position differentials of the
cluster may be identified before evaluating any contribution.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ}

namespace Diagram
variable (d : Diagram h t r s) {L : ℝ} {C : Finset (Fin d.n)}

def clusterAt (C : Finset (Fin d.n)) (L a : ℝ) :=
  ∫ τ in window (d.G.edgeSet C) a L, d.fixed (d.G.edgeSet C) τ a

def properAt (L a : ℝ) := ∑ C ∈ d.clusters, d.clusterAt C L a

def proper (L : ℝ) := ∑ C ∈ d.clusters, d.residue (d.G.edgeSet C) L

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
    (flow_partial d.allowed d.q hv ha.tight (List.mem_toFinset.mp e.prop) ρ hρ hab)

variable (hp₀ : 0 < h+t) (hc : 0 < r+s)
include hp₀ hc

theorem cluster_limit (hL : 0 < L) (ha : d.Cluster C) :
    Tendsto (d.clusterAt C L) (𝓝[>] 0) (𝓝 (d.residue (d.G.edgeSet C) L)) := by
  refine (d.residue_limit hp₀ hc hL (d.block_of_cluster ha)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a hp
  apply setIntegral_congr_fun (measurableSet_region _ _)
  intro τ hτ
  exact d.fixed_eq τ (fun i => lt_trans (show 0 < a from hp) (hτ i (Set.mem_univ _)).1) hp

theorem residue_congr (hL : 0 < L) (ha : d.Cluster C) (b : Probe d.n h t r s)
    (ρ : Fin d.n → Fin d.n) (hρ : ∀ i, ρ i = i ∨ i ∈ C ∧ ρ i ∈ C)
    (hab : ∀ x, pullForm d.D (d.m+1) h t r s (partialPull ρ (d.a x)) =
      pullForm d.D (d.m+1) h t r s (partialPull ρ (b.a x))) :
    d.residue (d.G.edgeSet C) L = (d.retest b).residue (d.G.edgeSet C) L := by
  apply tendsto_nhds_unique (d.cluster_limit hp₀ hc hL ha)
  refine ((d.retest b).cluster_limit hp₀ hc hL (C := C)
    ⟨ha.survives,ha.proper,ha.edges,ha.support,ha.tight,ha.quotient⟩).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a hp
  symm
  apply setIntegral_congr_fun (measurableSet_region _ _)
  intro τ hτ
  exact d.fixed_congr ha b ρ hρ hab hp τ (fun i =>
    lt_trans (show 0 < a from hp) (hτ i (Set.mem_univ _)).1)

theorem proper_limit (hL : 0 < L) :
    Tendsto (d.properAt L) (𝓝[>] 0) (𝓝 (d.proper L)) :=
  tendsto_finsetSum d.clusters fun _ h => d.cluster_limit hp₀ hc hL (d.mem_clusters.mp h)

theorem anomaly_eq (hL : 0 < L) : d.anomaly L = d.collision + d.proper L := by
  rw [d.anomaly_residues hp₀ hc hL,d.sum_clusters]
  rfl

theorem proper_small : Tendsto d.proper (𝓝[>] 0) (𝓝 0) := by
  have h := (d.collapse hc).sub_const d.collision
  rw [sub_self] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)
  rw [d.anomaly_eq hp₀ hc hL,add_sub_cancel_left]

end Diagram
namespace Series
variable {M : Type} [AddCommGroup M] [Module ℂ M] (x : Series h t r s M)
  {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : M →ₗ[ℂ] N)
  (hp₀ : 0 < h+t) (hc : 0 < r+s)

def properAt (L a : ℝ) : M := eval (fun d => d.properAt L a) x
def proper (L : ℝ) : M := eval (fun d => d.proper L) x

include hp₀ hc

theorem anomaly_eq {L : ℝ} (hL : 0 < L) : x.anomaly L = x.collision + x.proper L := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [anomaly,collision,proper,he,Diagram.anomaly_eq _ hp₀ hc hL,add_smul,Finset.sum_add_distrib]

theorem proper_limit {L : ℝ} (hL : 0 < L) :
    Tendsto (fun a => p (x.properAt L a)) (𝓝[>] 0) (𝓝 (p (x.proper L))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [properAt,proper,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.proper_limit hp₀ hc hL).smul tendsto_const_nhds

end Series
end HTProof.Graph.Defect.Intrinsic
end
