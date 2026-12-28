module

public import HTProof.Universal.IntrinsicContract
public import HTProof.Universal.IntrinsicExterior
public import HTProof.Universal.GraphFixedExterior

/-!
# Vertex sets and exterior parameters for mixed clusters

Section 7, U8(d). Exactly the connected tight clusters with sparse
quotient remain. Reindex the anomaly by their vertex sets and write
each trace using the original flux vector. Only the internal ratios
are integrated before the collision limit.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic.Diagram
open MeasureTheory Filter Topology BoxTrace
open scoped Classical

variable {h t r s : ℕ} (d : Diagram h t r s)
  {S : Finset (Fin (d.m+1))} {C : Finset (Fin d.n)}

structure Cluster (C : Finset (Fin d.n)) : Prop where
  survives : d.Survives
  proper : C ≠ Finset.univ
  edges : (d.G.edgeSet C).Nonempty
  support : ends d.G (d.G.edgeSet C) = C
  tight : tau d.D d.G d.E C h t r s = 0
  quotient : Sparse (outerMarks d.D C) (d.G.contract C) (outerSpecies d.G d.E C) h t r s

def clusters := Finset.univ.filter d.Cluster

theorem mem_clusters : C ∈ d.clusters ↔ d.Cluster C := by simp [clusters]

theorem cluster_inner (hc : 0 < r+s) (ha : d.Cluster C) :
    (d.G.induced C).Connected ∧ Laman (innerMarks d.D C) (d.G.induced C) (innerSpecies d.G d.E C) h t r s := by
  have hl := inner_laman (d.species hc ha.survives) (d.sparse_of_survives ha.survives) ha.tight
  exact ⟨hl.connected (inner_full ha.support),hl⟩

theorem cluster_outer (ha : d.Cluster C) :
    (d.G.contract C).Connected ∧ (outerMarks d.D C).Nonempty := by
  obtain ⟨e,he⟩ := ha.edges
  exact ⟨d.G.connected_contract C d.connected ⟨_,((d.G.mem_edgeSet C e).mp he).1⟩,
    outer_marked C d.marked⟩

theorem cluster_bulk (hc : 0 < r+s) (ha : d.Cluster C) (hn : ¬(C ∩ d.D).Nonempty) :
    (d.G.induced C).Laman (h+r) (t+s) := by
  have hl := (d.cluster_inner hc ha).2
  rw [Finset.not_nonempty_iff_eq_empty.mp (mt innerMarks_nonempty.mp hn)] at hl
  have he := hl.2.1
  rw [show (d.G.induced C).edgeSet ∅ = ∅ by ext; simp [mem_edgeList]] at he
  apply bulk_laman hc
  have h₁ := hl.1
  have h₂ := hl.2.2
  simp only [tau,he,Finset.inter_empty,Finset.card_empty,Nat.cast_zero,mul_zero,add_zero] at h₁
  refine ⟨h₁,fun U hu => ?_⟩
  simpa [tau,he] using h₂ U hu

theorem block_of_cluster (ha : d.Cluster C) : d.G.edgeSet C ∈ d.blocks :=
  d.mem_blocks.mpr ⟨d.G.edgeSet_proper d.connected ha.proper,
    ha.survives,ha.edges,⟨C,ha.tight,Finset.Subset.refl _⟩,
    maximal_of_sparse ha.support ha.edges ha.tight ha.quotient⟩

theorem cluster_of_block (hs : S ∈ d.blocks) :
    d.Cluster (ends d.G S) ∧ d.G.edgeSet (ends d.G S) = S := by
  obtain ⟨hp,hm⟩ := d.mem_blocks.mp hs
  obtain ⟨C,ht,rfl⟩ := d.induced hm
  obtain ⟨he,hτ⟩ := ends_tight (d.sparse_of_survives hm.1) ht hm.2.1
  refine ⟨⟨hm.1,?_,?_,?_,hτ,quotient_sparse (d.sparse_of_survives hm.1) hτ ?_⟩,he⟩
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

def fixed (S : Finset (Fin (d.m+1))) (τ : ↥(Sᶜ) → ℝ) (a : ℝ) : ℂ :=
  ∑ e : ↥S, ∫ u in BoxTrace.cube (↥(S.erase e.val)) 1,
    (a : ℂ) ^ (S.card-1) * d.vector e.val (collisionTimes e a τ u)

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

theorem anomaly_of_clusters (hp₀ : 0 < h+t) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)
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
  rw [d.anomaly_of_slices hp₀ hc hL g hl,d.sum_clusters]
  congr 1
  exact Finset.sum_congr rfl fun C ha => by rw [hg C ha]

end HTProof.Graph.Defect.Intrinsic.Diagram
end
