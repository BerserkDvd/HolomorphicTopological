module

public import HTProof.Universal.GraphContract
public import HTProof.Universal.GraphCritical

/-!
# Which quotients occur in the fixed-scale identity?

Layer U, statement U8(d). Index the proper terms by Laman vertex sets
with nonempty edge set. The blocks selected by the time estimates are
exactly those for which the contracted graph is sparse. U3 kills the
other quotient amplitudes, for arbitrary test forms and shift words.
-/

@[expose] public section

namespace HTProof.Graph

open MeasureTheory Complex Filter Topology BoxTrace

variable {n m H T k : ℕ} {L : ℝ} (G : Graph n (m + 1))

/-- Proper induced Laman graphs in the domain of the weight I. -/
noncomputable def properLamanSets (H T : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.erase Finset.univ).filter fun C =>
    (G.edgeSet C).Nonempty ∧ (G.induced C).Laman H T

theorem mem_properLamanSets {C : Finset (Fin n)} :
    C ∈ G.properLamanSets H T ↔
    C ≠ Finset.univ ∧ (G.edgeSet C).Nonempty ∧ (G.induced C).Laman H T := by
  classical
  simp [properLamanSets]

theorem card_ge_two {C : Finset (Fin n)} (hc : (G.edgeSet C).Nonempty) : 2 ≤ C.card := by
  obtain ⟨e, he⟩ := hc
  have hh := (G.mem_edgeSet C e).mp he
  exact Finset.one_lt_card.mpr ⟨_, hh.1, _, hh.2, G.src_ne_tgt e⟩

theorem edgeSet_proper (hg : G.Connected) {C : Finset (Fin n)} (hc : C ≠ Finset.univ) :
    G.edgeSet C ≠ Finset.univ := by
  intro h
  have hmem (e) : G.src e ∈ C ∧ G.tgt e ∈ C :=
    (G.mem_edgeSet C e).mp (by rw [h]; exact Finset.mem_univ _)
  apply hc
  apply Finset.eq_univ_of_forall
  intro v
  have hpath := hg (G.src 0) v
  induction hpath with
  | refl => exact (hmem 0).1
  | tail _ h _ =>
    obtain ⟨e, h⟩ := h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hmem e).2
    · exact (hmem e).1

theorem contract_mem_blocks (hg : G.Connected) (hd : 0 < H + T) {C : Finset (Fin n)}
    (hc : C ∈ G.properLamanSets H T) (hq : (G.contract C).Sparse H T) :
    G.edgeSet C ∈ G.properBlocks H T := by
  obtain ⟨hne, he, hl⟩ := G.mem_properLamanSets.mp hc
  have hs := G.sparse_of_induced_contract C hd hl.2 hq
  have hτ := (G.tau_induced_univ C).symm.trans hl.1
  have h2 := G.card_ge_two he
  have hmax := (G.contract_sparse_iff C hs h2 hτ).mp hq
  refine (G.mem_properBlocks _).mpr ⟨G.edgeSet_proper hg hne, hs, he,
    ⟨C, h2, hτ, rfl⟩, ?_⟩
  intro D _ hD hsub
  have hCD := G.tight_subset C hs hd hτ he hsub
  have hDC : D ⊆ C := by
    by_contra h
    exact (hmax D ⟨hCD, h⟩).ne hD.symm
  exact G.edgeSet_mono hDC

theorem exists_contract_of_block {S : Finset (Fin (m + 1))} (hd : 0 < H + T)
    (hb : S ∈ G.properBlocks H T) :
    ∃ C ∈ G.properLamanSets H T, (G.contract C).Sparse H T ∧ G.edgeSet C = S := by
  obtain ⟨hne, hs, he, ⟨C, h2, hτ, rfl⟩, hmax⟩ := (G.mem_properBlocks _).mp hb
  have hC : C ≠ Finset.univ := by
    rintro rfl
    exact hne (Finset.eq_univ_of_forall fun e => by simp [Graph.mem_edgeList])
  refine ⟨C, G.mem_properLamanSets.mpr ⟨hC, he, G.laman_induced C hs hτ⟩, ?_, rfl⟩
  apply (G.contract_sparse_iff C hs h2 hτ).mpr
  intro D hsub
  have hD := h2.trans (Finset.card_le_card hsub.1)
  refine (hs D hD).lt_of_ne ?_
  intro ht
  have h := hmax D hD ht.symm (G.edgeSet_mono hsub.1)
  exact hsub.2 (G.tight_subset D hs hd ht.symm (he.mono (G.edgeSet_mono hsub.1)) h)

theorem block_unique (hd : 0 < H + T) {C D : Finset (Fin n)}
    (hc : C ∈ G.properLamanSets H T) (hq : (G.contract C).Sparse H T)
    (hd' : D ∈ G.properLamanSets H T) (heq : G.edgeSet C = G.edgeSet D) : C = D := by
  obtain ⟨_, he, hl⟩ := G.mem_properLamanSets.mp hc
  obtain ⟨_, he', hl'⟩ := G.mem_properLamanSets.mp hd'
  have hs := G.sparse_of_induced_contract C hd hl.2 hq
  exact Finset.Subset.antisymm
    (G.tight_subset C hs hd ((G.tau_induced_univ C).symm.trans hl.1) he heq.le)
    (G.tight_subset D hs hd ((G.tau_induced_univ D).symm.trans hl'.1) he' heq.ge)

theorem WL_zero_of_not_sparse {N M : ℕ} (F : Graph N M) (hd : 0 < H + T)
    (hs : ¬ F.Sparse H T) (a : Form (Fin N → Space H T) (PosDir N H T))
    (q : Fin k → Fin M × Fin H) (L : ℝ) : F.WL a q L = 0 := by
  unfold Sparse at hs
  push Not at hs
  obtain ⟨D, hD, hneg⟩ := hs
  unfold WL
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  rw [F.wD_eq_zero hd D hD hneg a q (fun e => (ht e (Set.mem_univ e)).1), map_zero]

theorem WL_contract_zero (hg : G.Connected) (hd : 0 < H + T) {C : Finset (Fin n)}
    (hc : C ∈ G.properLamanSets H T) (hb : G.edgeSet C ∉ G.properBlocks H T)
    (a : Form (Fin (Cᶜ.card + 1) → Space H T) (PosDir (Cᶜ.card + 1) H T))
    (q : Fin k → Fin (G.edgeSet C)ᶜ.card × Fin H) (L : ℝ) : (G.contract C).WL a q L = 0 :=
  (G.contract C).WL_zero_of_not_sparse hd (fun hq => hb (G.contract_mem_blocks hg hd hc hq)) a q L

variable (F : Graph (n + 1) (m + 1))
  {b : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

/-- Reindex the traces by vertex sets. The density is only needed on
proper sets whose quotient is sparse. -/
theorem lowerFlux_of_vertex_traces (hg : F.Connected) (hd : 0 < H + T) (ha : IsTestData b)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L)
    (d : ∀ C : Finset (Fin (n + 1)), Density (F.edgeSet C)) (A : Finset (Fin (n + 1)) → ℂ)
    (hz : ∀ C ∈ F.properLamanSets H T, ¬ (F.contract C).Sparse H T → A C = 0)
    (hi : ∀ C ∈ F.properLamanSets H T, (F.contract C).Sparse H T →
      IntegrableOn (d C) (cube _ L) ∧ (∫ t in cube _ L, d C t) = A C)
    (ht : ∀ C ∈ F.properLamanSets H T, (F.contract C).Sparse H T →
      ∀ x y, Valid L x y → zeros x = F.edgeSet C →
        Tendsto (inner (face (F.wD b q)) x y) (𝓝[>] 0) (𝓝 (mass (F.edgeSet C) (d C) x y))) :
    F.lowerFlux b q L = F.wholeTerm b q + ∑ C ∈ F.properLamanSets H T, A C := by
  classical
  let R := fun S C => C ∈ F.properLamanSets H T ∧ (F.contract C).Sparse H T ∧ F.edgeSet C = S
  let g : ∀ S : Finset (Fin (m + 1)), Density S := fun S =>
    if h : ∃ C, R S C then h.choose_spec.2.2 ▸ d h.choose else 0
  have hget {C} (hc : C ∈ F.properLamanSets H T) (hq : (F.contract C).Sparse H T) :
      g (F.edgeSet C) = d C := by
    have h : ∃ D, R (F.edgeSet C) D := ⟨C, hc, hq, rfl⟩
    have he := F.block_unique hd hc hq h.choose_spec.1 h.choose_spec.2.2.symm
    unfold g
    rw [dite_eq_left h]
    generalize h.choose_spec.2.2 = heq
    revert heq
    rw [← he]
    intro heq
    rfl
  have hgi (S) (hs : S ∈ F.properBlocks H T) : IntegrableOn (g S) (cube _ L) := by
    obtain ⟨C, hc, hq, rfl⟩ := F.exists_contract_of_block hd hs
    rw [hget hc hq]
    exact (hi C hc hq).1
  have hgt : ∀ x y, Valid L x y → zeros x ∈ F.properBlocks H T →
      Tendsto (inner (face (F.wD b q)) x y) (𝓝[>] 0)
        (𝓝 (mass (zeros x) (g (zeros x)) x y)) := by
    intro x y hv hx
    obtain ⟨C, hc, hq, he⟩ := F.exists_contract_of_block hd hx
    rw [← he, hget hc hq]
    exact ht C hc hq x y hv he.symm
  rw [F.lowerFlux_of_maximal hg hd ha q hL g hgi hgt]
  congr 1
  symm
  let B := (F.properLamanSets H T).filter fun C => (F.contract C).Sparse H T
  have hsum : ∑ C ∈ F.properLamanSets H T, A C = ∑ C ∈ B, A C := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun C hc hne => hz C hc ?_).symm
    exact fun h => hne (Finset.mem_filter.mpr ⟨hc, h⟩)
  rw [hsum]
  refine Finset.sum_bij (fun C _ => F.edgeSet C) ?_ ?_ ?_ ?_
  · intro C hC
    obtain ⟨hc, hq⟩ := Finset.mem_filter.mp hC
    exact F.contract_mem_blocks hg hd hc hq
  · intro C hC D hD
    obtain ⟨hc, hq⟩ := Finset.mem_filter.mp hC
    exact F.block_unique hd hc hq (Finset.mem_filter.mp hD).1
  · intro S hs
    obtain ⟨C, hc, hq, he⟩ := F.exists_contract_of_block hd hs
    exact ⟨C, Finset.mem_filter.mpr ⟨hc, hq⟩, he⟩
  · intro C hC
    obtain ⟨hc, hq⟩ := Finset.mem_filter.mp hC
    rw [hget hc hq]
    exact (hi C hc hq).2.symm

end HTProof.Graph
