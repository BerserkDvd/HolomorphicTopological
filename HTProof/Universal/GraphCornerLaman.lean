module

public import HTProof.Universal.GraphCornerCritical
public import HTProof.Universal.GraphMixedFlux

/-!
# Indexing the quadratic relation by pairs of Laman graphs

Layer U, statement U7. When τ = 1 the maximal tight blocks correspond
bijectively to the proper induced Laman graphs with Laman quotient.
The contribution of such a pair is a hypothesis here. `Graph.u7` needs no such hypothesis.
-/

@[expose] public section

namespace HTProof.Graph

open MeasureTheory Filter Topology BoxTrace

variable {n m H T k : ℕ} (G : Graph (n + 1) (m + 1))

theorem mem_maximalLamanSets_iff (ht : G.tau H T Finset.univ = 1)
    {C : Finset (Fin (n + 1))} :
    C ∈ G.maximalLamanSets H T ↔ C ∈ G.properLamanSets H T ∧ (G.contract C).Laman H T := by
  classical
  rw [maximalLamanSets, Finset.mem_filter]
  refine ⟨fun h => ⟨h.1, ?_, h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
  have hC := (G.tau_induced_univ C).symm.trans (G.mem_properLamanSets.mp h.1).2.2.1
  have he : expand C Finset.univ = Finset.univ := by ext; simp
  rw [G.tau_contract_of_mem C (Finset.mem_univ _), he, ht, hC]
  norm_num

/-- The quadratic relation with each term specified by its local density.
At zero shift `Graph.lamanPair_eq_action` identifies these terms with the insertions of the weights.
This gives `Graph.u7`. -/
theorem quadratic_of_laman_rays (hg : G.Connected) (hs : G.Sparse H T) (hd : 0 < H + T)
    (ht : G.tau H T Finset.univ = 1) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H)
    (A : Finset (Fin (n + 1)) → ℂ)
    (ha : ∀ C ∈ G.properLamanSets H T, (G.contract C).Laman H T →
      G.IsCornerContribution T lam z q (G.edgeSet C) (A C)) :
    ∑ C ∈ G.maximalLamanSets H T, A C = 0 := by
  classical
  have hex : ∀ S ∈ G.properBlocks H T, ∃ C ∈ G.maximalLamanSets H T, G.edgeSet C = S := by
    intro S hS
    obtain ⟨C,hC,hq,he⟩ := G.exists_contract_of_block hd hS
    exact ⟨C,Finset.mem_filter.mpr ⟨hC,hq⟩,he⟩
  choose c hc he using hex
  let B := fun S => if h : S ∈ G.properBlocks H T then A (c S h) else 0
  have hb : ∀ S ∈ G.properBlocks H T, G.IsCornerContribution T lam z q S (B S) := by
    intro S hS
    obtain ⟨hC,hq⟩ := (G.mem_maximalLamanSets_iff ht).mp (hc S hS)
    have h := ha _ hC hq
    rw [he S hS] at h
    simpa only [B, dite_eq_left hS] using h
  rw [← G.quadratic_of_maximal_rays hg hs hd lam z q B hb]
  refine Finset.sum_bij (fun C _ => G.edgeSet C) ?_ ?_ ?_ ?_
  · intro C hC
    obtain ⟨hP,hQ⟩ := (G.mem_maximalLamanSets_iff ht).mp hC
    exact G.contract_mem_blocks hg hd hP hQ.2
  · intro C hC D hD
    obtain ⟨hP,hQ⟩ := (G.mem_maximalLamanSets_iff ht).mp hC
    exact G.block_unique hd hP hQ.2 ((G.mem_maximalLamanSets_iff ht).mp hD).1
  · exact fun S hS => ⟨c S hS, hc S hS, he S hS⟩
  · intro C hC
    obtain ⟨hP,hQ⟩ := (G.mem_maximalLamanSets_iff ht).mp hC
    have hS := G.contract_mem_blocks hg hd hP hQ.2
    have heq := G.block_unique hd hP hQ.2
      ((G.mem_maximalLamanSets_iff ht).mp (hc _ hS)).1 (he _ hS).symm
    simp only [B, dite_eq_left hS, ← heq]

end HTProof.Graph
