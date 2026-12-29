module

public import HTProof.Universal.DefectContract
public import HTProof.Universal.DefectExterior
public import HTProof.Universal.GraphFixedExterior

/-!
# The sets of vertices which can contribute to the anomaly

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). A proper set `C` of vertices of
the graph `Γ` is called a `Cluster` if `Γ[C]` has an edge, every vertex of `C` is an end of an edge
of `Γ[C]`, `τ(Γ[C]) = 0`, and the contracted graph `Γ(C)` satisfies `τ ≥ 0` for all induced graphs
with an edge. Moreover the restricted product of the propagators of `Γ` must not vanish identically,
since otherwise the anomaly is zero. The clusters correspond to the proper maximal sets of edges of
`DefectEliminate.lean` (`block_of_cluster`, `cluster_of_block`), so only they can contribute to the
anomaly.

For a cluster `C` the graph `Γ[C]` is connected, with `τ(Γ[C]) = 0` and `τ ≥ 0` for all its induced
graphs with an edge (`cluster_inner`). If `C` contains no vertex on the defect, `Γ[C]` is a Laman
graph (`cluster_bulk`).

Let the times of the edges of `Γ[C]` tend to zero together, at fixed times `τ` of the other edges.
Then `fixed` is the sum of the integrals over the faces where one of these times is equal to the
scale `a`, and the others are at most `a`. If its limit for `a → 0` is known for all clusters, then
the anomaly is known too (`anomaly_of_clusters`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Diagram
open MeasureTheory Filter Topology BoxTrace
open scoped Classical

variable {h t r s : ℕ} (d : Diagram h t r s)
  {S : Finset (Fin (d.m+1))} {C : Finset (Fin d.n)}

/-- The conditions under which a proper set `C` of vertices can contribute to the anomaly. -/
structure Cluster (C : Finset (Fin d.n)) : Prop where
  /-- The restricted product of the propagators is not identically zero. -/
  survives : Survives d.D d.G h t r s
  /-- Not all vertices belong to `C`. -/
  proper : C ≠ Finset.univ
  /-- The induced graph has an edge. -/
  edges : (d.G.edgeSet C).Nonempty
  /-- Every vertex of `C` is an end of an edge of the induced graph. -/
  support : ends d.G (d.G.edgeSet C) = C
  /-- The induced graph has `τ(Γ[C]) = 0`. -/
  tight : tau d.D d.G C h t r s = 0
  /-- The contracted graph satisfies `τ ≥ 0` for all induced graphs with an edge. -/
  quotient : Sparse (outerMarks d.D C) (d.G.contract C) h t r s

/-- The set of all clusters. -/
def clusters := Finset.univ.filter d.Cluster

/-- The elements of `clusters` are the clusters. -/
theorem mem_clusters : C ∈ d.clusters ↔ d.Cluster C := by simp [clusters]

/-- The induced graph of a cluster is connected, its number `τ` is zero, and `τ ≥ 0` for all its
induced graphs with an edge. -/
theorem cluster_inner (ha : d.Cluster C) :
    (d.G.induced C).Connected ∧ Laman (innerMarks d.D C) (d.G.induced C) h t r s := by
  have hl := inner_laman ha.survives.sparse ha.tight
  exact ⟨hl.connected (inner_full ha.support),hl⟩

/-- The contracted graph is connected and has a vertex on the defect. -/
theorem cluster_outer (ha : d.Cluster C) :
    (d.G.contract C).Connected ∧ (outerMarks d.D C).Nonempty := by
  obtain ⟨e,he⟩ := ha.edges
  exact ⟨d.G.connected_contract C d.connected ⟨_,((d.G.mem_edgeSet C e).mp he).1⟩,
    outer_marked C d.marked⟩

/-- The induced graph of a cluster without vertices on the defect is a Laman graph in the bulk. -/
theorem cluster_bulk (hc : 0 < r+s) (ha : d.Cluster C) (hn : ¬(C ∩ d.D).Nonempty) :
    (d.G.induced C).Laman (h+r) (t+s) := by
  have hl := (d.cluster_inner ha).2
  rw [Finset.not_nonempty_iff_eq_empty.mp (mt innerMarks_nonempty.mp hn)] at hl
  exact bulk_laman hc hl

/-- The edges of the induced graph of a cluster are a proper maximal set of edges. -/
theorem block_of_cluster (ha : d.Cluster C) : d.G.edgeSet C ∈ d.blocks :=
  d.mem_blocks.mpr ⟨d.G.edgeSet_proper d.connected ha.proper,
    ha.survives,ha.edges,⟨C,ha.tight,Finset.Subset.refl _⟩,
    maximal_of_sparse ha.support ha.edges ha.tight ha.quotient⟩

/-- The ends of the edges in a proper maximal set of edges form a cluster, and the set consists of
all edges of its induced graph. -/
theorem cluster_of_block (hs : S ∈ d.blocks) :
    d.Cluster (ends d.G S) ∧ d.G.edgeSet (ends d.G S) = S := by
  obtain ⟨hp,hm⟩ := d.mem_blocks.mp hs
  obtain ⟨C,ht,rfl⟩ := d.induced hm
  obtain ⟨he,hτ⟩ := ends_tight hm.1.sparse ht hm.2.1
  refine ⟨⟨hm.1,?_,?_,?_,hτ,quotient_sparse hm.1.sparse hτ ?_⟩,he⟩
  · intro h
    apply hp
    change d.G.edgeSet C = _
    change ends d.G (d.G.edgeSet C) = _ at h
    rw [← he,h]
    exact Finset.eq_univ_of_forall fun i => by simp [Graph.mem_edgeList]
  · rw [he]
    exact hm.2.1
  · rw [he]
  · rw [he]
    exact hm.2.2.2

/-- A sum over the proper maximal sets of edges is a sum over the clusters. -/
theorem sum_clusters (F : Finset (Fin (d.m+1)) → ℂ) :
    ∑ S ∈ d.blocks, F S = ∑ C ∈ d.clusters, F (d.G.edgeSet C) := by
  symm
  refine Finset.sum_bij (fun C _ => d.G.edgeSet C)
    (fun _ h => d.block_of_cluster (d.mem_clusters.mp h)) ?_ ?_ (fun _ _ => rfl)
  · intro A ha B hb he
    exact (d.mem_clusters.mp ha).support.symm.trans
      ((congrArg (ends d.G) he).trans (d.mem_clusters.mp hb).support)
  · intro S hs
    exact ⟨_,d.mem_clusters.mpr (d.cluster_of_block hs).1,(d.cluster_of_block hs).2⟩

/-- The sum over the edges `e` in `S` of the integrals over the face `{t_e = a}`, with the times `τ`
of the edges outside `S`. The other edges in `S` have the times `a u_i`, and one integrates over
`0 < u_i ≤ 1` with the Jacobian of this scaling. -/
def fixed (S : Finset (Fin (d.m+1))) (τ : ↥(Sᶜ) → ℝ) (a : ℝ) : ℂ :=
  ∑ e : ↥S, ∫ u in BoxTrace.cube (↥(S.erase e.val)) 1,
    (a : ℂ) ^ (S.card-1) * d.vector e.val (collisionTimes e a τ u)

/-- The sum `fixed` is the integral over the lower faces at fixed times of the edges outside `S`. -/
theorem fixed_eq (τ : ↥(Sᶜ) → ℝ) (hτ : ∀ i, 0 < τ i) {a : ℝ} (ha : 0 < a) :
    slicedInner d.faces S a τ = d.fixed S τ a := by
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold slicedFace
  apply setIntegral_congr_fun (measurableSet_region _ _)
  intro u hu
  have hp (j) : 0 < joinTimes e (τ,u) j := by
    rw [joinTimes_apply]
    rcases splitIndex e j with i|i
    · exact hτ i
    · exact (hu i (Set.mem_univ _)).1
  dsimp only
  rw [BoxTrace.ray,inner_jacobian e ha,Complex.real_smul,Complex.ofReal_pow,
    d.faces_eq e.val ha (u := rescale (mask S ∘ e.val.succAbove) a (joinTimes e (τ,u)))
      (fun j => mul_pos (factor_pos _ ha _) (hp j)),collisionTimes_eq]

/-- **The anomaly from the limits for the clusters**: it is `collision` plus the sum over the
clusters of the integrals of the limits over the times of the other edges in `(0, L]`. -/
theorem anomaly_of_clusters (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)
    (f : ∀ C : Finset (Fin d.n), Density (d.G.edgeSet C))
    (hf : ∀ C ∈ d.clusters, ∀ τ : ↥((d.G.edgeSet C)ᶜ) → ℝ, (∀ i, 0 < τ i) →
      Tendsto (d.fixed (d.G.edgeSet C) τ) (𝓝[>] 0) (𝓝 (f C τ))) :
    d.anomaly L = d.collision +
      ∑ C ∈ d.clusters, ∫ τ in BoxTrace.cube (↥((d.G.edgeSet C)ᶜ)) L, f C τ := by
  let g : ∀ S : Finset (Fin (d.m+1)), Density S := fun S =>
    if hh : d.G.edgeSet (ends d.G S) = S then cast (congrArg Density hh) (f (ends d.G S)) else 0
  have hg (C) (ha : C ∈ d.clusters) : g (d.G.edgeSet C) = f C := by
    have he := (d.mem_clusters.mp ha).support
    have hx (A : Finset (Fin d.n)) (h : A = C) (hh : d.G.edgeSet A = d.G.edgeSet C) :
        cast (congrArg Density hh) (f A) = f C := by subst A; rfl
    unfold g
    rw [dite_eq_left (congrArg d.G.edgeSet he)]
    exact hx _ he (congrArg d.G.edgeSet he)
  have hl (S) (hs : S ∈ d.blocks) : d.SliceLimit S (g S) := by
    obtain ⟨C,hC,rfl⟩ : ∃ C ∈ d.clusters, d.G.edgeSet C = S :=
      ⟨_,d.mem_clusters.mpr (d.cluster_of_block hs).1,(d.cluster_of_block hs).2⟩
    rw [hg C hC]
    exact fun τ hτ => (hf C hC τ hτ).congr'
      (eventually_nhdsWithin_of_forall fun _ ha => (d.fixed_eq τ hτ ha).symm)
  rw [d.anomaly_of_slices hc hL g hl,d.sum_clusters]
  congr 1
  exact Finset.sum_congr rfl fun C ha => by rw [hg C ha]

end HTProof.Graph.Defect.Diagram
end
