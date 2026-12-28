module

public import HTProof.Universal.GraphTree
public import HTProof.Universal.GraphSymmetry

/-!
# The Laman condition and the rank of the first edges

Layer U of `SPEC.md`, section 3.1; a step towards statement U6. No field appears here.

`Graph.Laman` is the condition of `SPEC.md`: `τ(Γ) = 0` and `τ(Γ[S]) ≥ 0` for every set `S` of
at least two vertices. `Graph.rank_of_tau_nonneg`: if `τ(Γ[S]) ≥ 0` for all such `S` then, for
`N ≥ 1`, the first `N` edges satisfy `(d - 1) N + 1 ≤ d r_N`, where `d = H + T` and `r_N` is
the number of edges of the greedy spanning tree among them. The proof groups the vertices into
the classes connected by the first `N` edges, applies the condition to each class, and counts
the dimension of the span of the incidence vectors. Since `τ` does not depend on the order of
the edges (`Graph.tau_permEdges`), the same holds for every reordering
(`Graph.rank_permEdges_of_tau_nonneg`).
-/

@[expose] public section

namespace HTProof

variable {n m H T : ℕ}

/-- The Laman condition of `SPEC.md`, section 3.1. -/
def Graph.Laman {N M : ℕ} (G : Graph N M) (H T : ℕ) : Prop :=
  G.tau H T Finset.univ = 0 ∧ ∀ S : Finset (Fin N), 2 ≤ S.card → 0 ≤ G.tau H T S

/-- The number of edges of an induced graph does not depend on the order of the edges. -/
theorem Graph.length_edgeList_permEdges {N M : ℕ} (G : Graph N M) (σ : Equiv.Perm (Fin M))
    (S : Finset (Fin N)) :
    ((G.permEdges σ).edgeList S).length = (G.edgeList S).length := by
  classical
  have h : ∀ G' : Graph N M, (G'.edgeList S).length
      = (Finset.univ.filter fun e => G'.src e ∈ S ∧ G'.tgt e ∈ S).card := by
    intro G'
    rw [Graph.edgeList, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
    congr 1
    ext e
    simp
  rw [h, h]
  refine Finset.card_bij (fun e _ => σ e) ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  · intro e _ e' _ h
    exact σ.injective h
  · intro e he
    refine ⟨σ.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply e⟩
    change G.src (σ (σ.symm e)) ∈ S ∧ G.tgt (σ (σ.symm e)) ∈ S
    rw [σ.apply_symm_apply]
    exact (Finset.mem_filter.mp he).2

/-- The number `τ` of an induced graph does not depend on the order of the edges. -/
theorem Graph.tau_permEdges {N M : ℕ} (G : Graph N M) (σ : Equiv.Perm (Fin M))
    (S : Finset (Fin N)) : (G.permEdges σ).tau H T S = G.tau H T S := by
  rw [Graph.tau, Graph.tau, G.length_edgeList_permEdges]

/-- At a critical scale the shrinking edges lie in one tight vertex set.
For d > 1 they exhaust its induced edges. In d = 1 the rank count alone
cannot detect parallel edges left outside. -/
def Graph.Critical (G : Graph n m) (H T : ℕ) (S : Finset (Fin m)) : Prop :=
  ∃ C : Finset (Fin n), 2 ≤ C.card ∧ G.tau H T C = 0 ∧
    S ⊆ (G.edgeList C).toFinset ∧ (1 < H + T → (G.edgeList C).toFinset ⊆ S)

/-- Rank inequality together with the equality case. -/
theorem Graph.rank_and_critical (G : Graph (n + 1) m)
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S) (N : ℕ) (hN1 : 1 ≤ N)
    (hNm : N ≤ m) :
    (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun j => j.val < N).card + N ∧
    (0 < H + T → (H + T) * (G.tree.filter fun j => j.val < N).card + N <
      (H + T) * N + 2 → G.Critical H T (Finset.univ.filter fun e => e.val < N)) := by
  classical
  rcases Nat.eq_zero_or_pos (H + T) with hd | hd
  · rw [hd, zero_mul, zero_mul]
    exact ⟨by omega, by omega⟩
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ (Fin n → ℝ),
      W = Submodule.span ℝ (G.incVec '' {j | j.val < N}) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = (G.tree.filter fun j => j.val < N).card := ⟨_, rfl⟩
  -- the dimension of the span of the first incidence vectors
  have hWr : Module.finrank ℝ W ≤ r := by
    have hle : W ≤ Submodule.span ℝ
        (↑((G.tree.filter fun j => j.val < N).image G.incVec) : Set (Fin n → ℝ)) := by
      rw [hW]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      have hmem := mem_span_greedy ℝ G.incVec j
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨k, ⟨hk, hkj⟩, rfl⟩
      rw [Finset.coe_image]
      exact ⟨k, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hk, lt_of_le_of_lt (Fin.le_def.mp hkj) hj⟩), rfl⟩
    calc Module.finrank ℝ W
        ≤ Module.finrank ℝ (Submodule.span ℝ
          (↑((G.tree.filter fun j => j.val < N).image G.incVec) : Set (Fin n → ℝ))) :=
          Submodule.finrank_mono hle
      _ ≤ ((G.tree.filter fun j => j.val < N).image G.incVec).card :=
          finrank_span_finset_le_card _
      _ ≤ r := by
          rw [hr]
          exact Finset.card_image_le
  -- the unit vectors of the vertices, the last vertex being at the origin
  obtain ⟨ε, hε⟩ : ∃ ε : Fin (n + 1) → (Fin n → ℝ),
      ε = fun v u => if v = Fin.castSucc u then 1 else 0 := ⟨_, rfl⟩
  have hinc : ∀ e, G.incVec e = ε (G.src e) - ε (G.tgt e) := fun e => by
    rw [hε]
    rfl
  have hedgeW : ∀ e : Fin m, e.val < N → ε (G.src e) - ε (G.tgt e) ∈ W := fun e he => by
    rw [← hinc, hW]
    exact Submodule.subset_span ⟨e, he, rfl⟩
  -- the largest vertex of each class
  obtain ⟨rep, hrep⟩ : ∃ rep : Fin (n + 1) → Fin (n + 1),
      rep = fun v => (Finset.univ.filter fun w => ε w - ε v ∈ W).sup id := ⟨_, rfl⟩
  have hrepW : ∀ v, ε (rep v) - ε v ∈ W := by
    intro v
    obtain ⟨w, hw, hsup⟩ := Finset.exists_mem_eq_sup
      (Finset.univ.filter fun w => ε w - ε v ∈ W) ⟨v, by simp⟩ id
    have hv : rep v = w := by
      rw [hrep]
      exact hsup
    rw [hv]
    exact (Finset.mem_filter.mp hw).2
  have hrep_eq : ∀ v w, ε w - ε v ∈ W → rep w = rep v := by
    intro v w hwv
    have hset : (Finset.univ.filter fun u => ε u - ε w ∈ W)
        = Finset.univ.filter fun u => ε u - ε v ∈ W := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have h2 : ε u - ε v = (ε u - ε w) + (ε w - ε v) := by abel
        rw [h2]
        exact W.add_mem h hwv
      · intro h
        have h2 : ε u - ε w = (ε u - ε v) - (ε w - ε v) := by abel
        rw [h2]
        exact W.sub_mem h hwv
    rw [hrep]
    simp only
    rw [hset]
  have hrep_idem : ∀ v, rep (rep v) = rep v := fun v => hrep_eq v (rep v) (hrepW v)
  have hrep_last : rep (Fin.last n) = Fin.last n := by
    refine le_antisymm (Fin.le_last _) ?_
    have hmem : Fin.last n ∈ Finset.univ.filter fun w => ε w - ε (Fin.last n) ∈ W :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [sub_self]
        exact W.zero_mem⟩
    have h := Finset.le_sup (f := id) hmem
    rw [hrep]
    exact h
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin (n + 1)), R = Finset.univ.image rep := ⟨_, rfl⟩
  have hrepR : ∀ v, rep v ∈ R := fun v => by
    rw [hR]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have hRfix : ∀ c ∈ R, rep c = c := by
    intro c hc
    rw [hR, Finset.mem_image] at hc
    obtain ⟨v, -, rfl⟩ := hc
    exact hrep_idem v
  have hlastR : Fin.last n ∈ R := by
    have h := hrepR (Fin.last n)
    rwa [hrep_last] at h
  -- the vertices which are not the largest of their class give independent vectors
  have hcompl : n + 1 ≤ R.card + Module.finrank ℝ W := by
    have hli : LinearIndependent ℝ
        (fun v : {v : Fin (n + 1) // v ∉ R} => ε v.1 - ε (rep v.1)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i₀
      have hne : i₀.1 ≠ Fin.last n := fun h => i₀.2 (h ▸ hlastR)
      have hval := congrFun hg (i₀.1.castPred hne)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Pi.zero_apply] at hval
      have hrepne : ∀ i : {v : Fin (n + 1) // v ∉ R}, ¬rep i.1 = i₀.1 := fun i h =>
        i₀.2 (h ▸ hrepR i.1)
      rw [Finset.sum_eq_single i₀] at hval
      · have h1 : ε i₀.1 (i₀.1.castPred hne) = 1 := by
          rw [hε]
          simp only [Fin.castSucc_castPred, ↓reduceIte]
        have h2 : ε (rep i₀.1) (i₀.1.castPred hne) = 0 := by
          rw [hε]
          simp only [Fin.castSucc_castPred, hrepne i₀, ↓reduceIte]
        rw [h1, h2] at hval
        simpa using hval
      · intro i _ hi
        have hi' : ¬i.1 = i₀.1 := fun h => hi (Subtype.ext h)
        have h1 : ε i.1 (i₀.1.castPred hne) = 0 := by
          rw [hε]
          simp only [Fin.castSucc_castPred, hi', ↓reduceIte]
        have h2 : ε (rep i.1) (i₀.1.castPred hne) = 0 := by
          rw [hε]
          simp only [Fin.castSucc_castPred, hrepne i, ↓reduceIte]
        rw [h1, h2]
        simp
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    have hspan : Submodule.span ℝ
        (Set.range fun v : {v : Fin (n + 1) // v ∉ R} => ε v.1 - ε (rep v.1)) ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨v, rfl⟩
      have h := W.neg_mem (hrepW v.1)
      rwa [neg_sub] at h
    have hmono := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli] at hmono
    have hsub : Fintype.card {v : Fin (n + 1) // v ∉ R} = (n + 1) - R.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    omega
  -- the first edges, class by class
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin m), F = Finset.univ.filter fun e : Fin m => e.val < N :=
    ⟨_, rfl⟩
  have hFcard : F.card = N := by
    rw [hF, Fin.card_filter_val_lt, min_eq_right hNm]
  have hFN : ∀ e ∈ F, e.val < N := fun e he => by
    rw [hF] at he
    exact (Finset.mem_filter.mp he).2
  have htgt : ∀ e ∈ F, rep (G.tgt e) = rep (G.src e) := by
    intro e he
    refine hrep_eq _ _ ?_
    have h := W.neg_mem (hedgeW e (hFN e he))
    rwa [neg_sub] at h
  have hNsum : N = ∑ c ∈ R, (F.filter fun e => rep (G.src e) = c).card := by
    rw [← hFcard]
    exact Finset.card_eq_sum_card_fiberwise fun e _ => hrepR (G.src e)
  have hVsum : n + 1 = ∑ c ∈ R, (Finset.univ.filter fun v => rep v = c).card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (n + 1))))
      (t := R) (f := rep) fun v _ => hrepR v
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hd1 : (1 : ℤ) ≤ ((H + T : ℕ) : ℤ) := by exact_mod_cast hd
  have hclass : ∀ c ∈ R,
      (((H + T : ℕ) : ℤ) - 1) * ((F.filter fun e => rep (G.src e) = c).card : ℤ)
        + (if (F.filter fun e => rep (G.src e) = c).Nonempty then 1 else 0)
      ≤ ((H + T : ℕ) : ℤ) * (((Finset.univ.filter fun v => rep v = c).card : ℤ) - 1) := by
    intro c hc
    obtain ⟨C, hC⟩ : ∃ C : Finset (Fin (n + 1)), C = Finset.univ.filter fun v => rep v = c :=
      ⟨_, rfl⟩
    obtain ⟨Fc, hFc⟩ : ∃ Fc : Finset (Fin m), Fc = F.filter fun e => rep (G.src e) = c :=
      ⟨_, rfl⟩
    rw [← hC, ← hFc]
    have hmemC : ∀ v, v ∈ C ↔ rep v = c := fun v => by
      rw [hC]
      simp
    have hC1 : (1 : ℤ) ≤ C.card := by
      have h : 1 ≤ C.card := Finset.card_pos.mpr ⟨c, (hmemC c).mpr (hRfix c hc)⟩
      exact_mod_cast h
    have hFcmem : ∀ e ∈ Fc, e ∈ F ∧ rep (G.src e) = c := fun e he => by
      rw [hFc] at he
      exact Finset.mem_filter.mp he
    by_cases hne : Fc.Nonempty
    · simp only [hne, ↓reduceIte]
      obtain ⟨e, he⟩ := hne
      have hsrc : G.src e ∈ C := (hmemC _).mpr (hFcmem e he).2
      have htgt' : G.tgt e ∈ C :=
        (hmemC _).mpr ((htgt e (hFcmem e he).1).trans (hFcmem e he).2)
      have hC2 : 2 ≤ C.card :=
        Finset.one_lt_card.mpr ⟨G.src e, hsrc, G.tgt e, htgt', G.src_ne_tgt e⟩
      have hLam := hL C hC2
      have hsub : Fc.card ≤ (G.edgeList C).length := by
        have h1 : Fc ⊆ (G.edgeList C).toFinset := by
          intro e' he'
          rw [List.mem_toFinset, G.mem_edgeList]
          exact ⟨(hmemC _).mpr (hFcmem e' he').2,
            (hmemC _).mpr ((htgt e' (hFcmem e' he').1).trans (hFcmem e' he').2)⟩
        exact (Finset.card_le_card h1).trans (List.toFinset_card_le _)
      rw [Graph.tau] at hLam
      have hsub' : (Fc.card : ℤ) ≤ ((G.edgeList C).length : ℤ) := by exact_mod_cast hsub
      nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hsub'), hLam]
    · simp only [hne, ↓reduceIte, add_zero]
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero, mul_zero]
      nlinarith
  have hsum := Finset.sum_le_sum hclass
  have hN' : (∑ c ∈ R, ((F.filter fun e => rep (G.src e) = c).card : ℤ)) = N := by
    exact_mod_cast hNsum.symm
  have hV' : (∑ c ∈ R, ((Finset.univ.filter fun v => rep v = c).card : ℤ)) = (n : ℤ) + 1 := by
    exact_mod_cast hVsum.symm
  have hL1 : ∑ c ∈ R, ((((H + T : ℕ) : ℤ) - 1)
          * ((F.filter fun e => rep (G.src e) = c).card : ℤ)
        + (if (F.filter fun e => rep (G.src e) = c).Nonempty then 1 else 0))
      = (((H + T : ℕ) : ℤ) - 1) * N
        + ∑ c ∈ R, (if (F.filter fun e => rep (G.src e) = c).Nonempty then (1 : ℤ) else 0) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hN']
  have hR1 : ∑ c ∈ R, ((H + T : ℕ) : ℤ)
          * (((Finset.univ.filter fun v => rep v = c).card : ℤ) - 1)
      = ((H + T : ℕ) : ℤ) * ((n : ℤ) + 1 - R.card) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hV', Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hL1, hR1] at hsum
  have hone : (1 : ℤ)
      ≤ ∑ c ∈ R, (if (F.filter fun e => rep (G.src e) = c).Nonempty then (1 : ℤ) else 0) := by
    obtain ⟨e, he⟩ : F.Nonempty := Finset.card_pos.mp (by rw [hFcard]; exact hN1)
    have hmem : (F.filter fun e' => rep (G.src e') = rep (G.src e)).Nonempty :=
      ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    have hle := Finset.single_le_sum
      (f := fun c => if (F.filter fun e' => rep (G.src e') = c).Nonempty then (1 : ℤ) else 0)
      (fun c _ => by split_ifs <;> norm_num) (hrepR (G.src e))
    simp only [hmem, ↓reduceIte] at hle
    exact hle
  have hfin : (n : ℤ) + 1 ≤ R.card + r := by
    exact_mod_cast hcompl.trans (Nat.add_le_add_left hWr _)
  have h3 : ((H + T : ℕ) : ℤ) * ((n : ℤ) + 1 - R.card) ≤ ((H + T : ℕ) : ℤ) * r :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hgoal : ((H + T : ℕ) : ℤ) * N + 1 ≤ ((H + T : ℕ) : ℤ) * r + N := by linarith
  rw [← hr, ← hF]
  refine ⟨by exact_mod_cast hgoal, ?_⟩
  intro _ htight
  have heq : ((H + T : ℕ) : ℤ) * r + N = ((H + T : ℕ) : ℤ) * N + 1 := by
    have hlt : ((H + T : ℕ) : ℤ) * r + N < ((H + T : ℕ) : ℤ) * N + 2 := by
      exact_mod_cast htight
    omega
  -- Each class carrying an edge costs at least one unit of the rank bound.
  let B := R.filter fun c => (F.filter fun e => rep (G.src e) = c).Nonempty
  have hB : B.card = 1 := by
    have h : (B.card : ℤ) = 1 := by
      unfold B
      rw [← Finset.sum_boole]
      linarith
    exact_mod_cast h
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hB
  have hcR : c ∈ R := (Finset.mem_filter.mp (show c ∈ B by simp [hc])).1
  let C := Finset.univ.filter fun v => rep v = c
  have hmem (v) : v ∈ C ↔ rep v = c := by simp [C]
  have hsub : F ⊆ (G.edgeList C).toFinset := by
    intro e he
    have hsrc : rep (G.src e) ∈ B := Finset.mem_filter.mpr
      ⟨hrepR _, e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    rw [hc, Finset.mem_singleton] at hsrc
    rw [List.mem_toFinset, G.mem_edgeList, hmem, hmem]
    exact ⟨hsrc, (htgt e he).trans hsrc⟩
  obtain ⟨e, he⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
  have hends := (G.mem_edgeList C e).mp (List.mem_toFinset.mp (hsub he))
  have hC2 : 2 ≤ C.card :=
    Finset.one_lt_card.mpr ⟨G.src e, hends.1, G.tgt e, hends.2, G.src_ne_tgt e⟩
  have hC1 : (C.card : ℤ) ≤ r + 1 := by
    have hdis : Disjoint C (R.erase c) := by
      refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      obtain ⟨hne, hvR⟩ := Finset.mem_erase.mp hv'
      exact hne ((hRfix v hvR).symm.trans ((hmem v).mp hv))
    have h := Finset.card_le_univ (C ∪ R.erase c)
    rw [Finset.card_union_of_disjoint hdis, Finset.card_erase_of_mem hcR, Fintype.card_fin] at h
    omega
  have hlen : (N : ℤ) ≤ (G.edgeList C).length := by
    rw [← hFcard]
    exact_mod_cast (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  have hτ := hL C hC2
  unfold Graph.tau at hτ
  have hdc := mul_le_mul_of_nonneg_left hC1 (show 0 ≤ ((H + T : ℕ) : ℤ) by omega)
  refine ⟨C, hC2, ?_, hsub, ?_⟩
  · unfold Graph.tau
    linarith [mul_le_mul_of_nonneg_left hlen (sub_nonneg.mpr hd1)]
  · intro hd2
    have hle : (G.edgeList C).length ≤ N := by
      by_contra! h
      have hlt : (N : ℤ) < (G.edgeList C).length := by exact_mod_cast h
      linarith [mul_lt_mul_of_pos_left hlt (show 0 < ((H + T : ℕ) : ℤ) - 1 by omega)]
    exact (Finset.eq_of_subset_of_card_le hsub
      ((List.toFinset_card_le _).trans (hle.trans_eq hFcard.symm))).ge

/-- **The rank inequality from the Laman inequalities.** -/
theorem Graph.rank_of_tau_nonneg (G : Graph (n + 1) m)
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S) (N : ℕ) (hN1 : 1 ≤ N)
    (hNm : N ≤ m) :
    (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun j => j.val < N).card + N :=
  (G.rank_and_critical hL N hN1 hNm).1

/-- The rank inequality for every reordering of the edges. -/
theorem Graph.rank_permEdges_of_tau_nonneg (G : Graph (n + 1) m)
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (σ : Equiv.Perm (Fin m)) (N : ℕ) (hN1 : 1 ≤ N) (hNm : N ≤ m) :
    (H + T) * N + 1
      ≤ (H + T) * ((G.permEdges σ).tree.filter fun j => j.val < N).card + N :=
  (G.permEdges σ).rank_of_tau_nonneg (fun S hS => by
    rw [G.tau_permEdges]
    exact hL S hS) N hN1 hNm

end HTProof
