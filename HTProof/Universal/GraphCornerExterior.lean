module

public import HTProof.Universal.GraphCornerGap
public import HTProof.Universal.GraphExteriorBound

/-!
# Uniform control up to the next collision

Layer U, statement U7. In a sector of a maximal block, every prefix
containing an exterior edge has strict rank. Move the square root from
that edge to the frozen time one. This gives the missing integrable
power in the unscaled exterior coordinates.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology BoxTrace Function

variable {n m H T k : ℕ} (G : Graph (n + 1) (m + 1)) {S : Finset (Fin (m + 1))}

theorem rankTail_plane (hd : 0 < H + T) (hs : G.MaximalTight H T S)
    (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) (hj : σ j ∉ S)
    (hsub : ∀ i, σ i ∈ S → i < j) : (G.permEdges σ).RankTail (H + T) j := by
  intro N hjN hN
  by_contra! hlt
  have hs' : (G.permEdges σ).Sparse H T := by
    intro D hD
    rw [tau_permEdges]
    exact hs.1 D hD
  obtain ⟨D,hD,hτ,hsub',_⟩ :=
    ((G.permEdges σ).rank_and_critical hs' N (by omega) hN).2 hd hlt
  rw [tau_permEdges] at hτ
  have hP (l : Fin (m + 1)) (hl : l.val < N) : σ l ∈ (G.edgeList D).toFinset := by
    have h := hsub' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
    simpa only [List.mem_toFinset, mem_edgeList, permEdges, Function.comp_apply] using h
  refine hj (hs.2.2.2 D hD hτ ?_ (hP j hjN))
  intro l hl
  obtain ⟨a,rfl⟩ := σ.surjective l
  exact hP a (lt_trans (show a.val < j.val from hsub a hl) hjN)

theorem frozen_exterior_bound (hg : G.Connected) (hd : 0 < H + T) (hs : G.MaximalTight H T S)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (i e : Fin (m + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ timeCube (m + 1), t i = 1 →
      ∀ j ∉ S, (∀ l ∈ S, t l < t j) →
        ‖cornerCoeff i e (G.omegaD T lam z q t)‖ * (∏ l ∈ Finset.univ.erase e, t l) ≤
          C * Real.sqrt (t j) := by
  obtain ⟨C,hC,hb⟩ := G.marked_linear_gap hg hs.1 lam z q e (cornerCoeff i e)
    (cornerCoeff_monomial i e)
  refine ⟨C,hC,fun t ht hi j hj hsep => ?_⟩
  have hp (l) := (ht l (Set.mem_univ _)).1
  obtain ⟨σ,hm,hlast⟩ := exists_sort_last t i (fun l => (ht l (Set.mem_univ _)).2.trans_eq hi.symm)
  have hr := G.rankTail_plane hd hs σ (σ.symm j) (by simpa using hj)
    (fun a ha => hm.reflect_lt (by simpa using hsep (σ a) ha))
  have h := hb t ht σ hm j (Fin.last m)
    (fun N hN hN' => hr N hN (hN'.trans (Fin.last m).isLt.le)) e
  rw [hlast, hi, Real.sqrt_one, ← mul_div_assoc, mul_one, div_le_iff₀ (Real.sqrt_pos.mpr (hp j)),
    Real.mul_self_sqrt (hp e).le, ← Finset.mul_prod_erase _ t (Finset.mem_univ e)] at h
  apply le_of_mul_le_mul_right _ (hp e)
  convert h using 1 <;> ring

theorem corner_exterior_bound (hg : G.Connected) (hd : 0 < H + T)
    (hs : G.MaximalTight H T S) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H)
    {i : Fin (m + 1)} (hi : i ∉ S) (e : ↥S) :
    ExteriorBound (face ((G.omegaD T lam z q).onSide i 1)) S 1 e.val := by
  obtain ⟨C,hC,hb⟩ := G.frozen_exterior_bound hg hd hs lam z q i e.val
  refine ⟨C,hC,fun r hr hr1 v hv j hj hsep => ?_⟩
  let t := e.val.insertNth (α := fun _ => ℝ) r v
  have ht : t ∈ timeCube (m + 1) := by
    intro l _
    obtain rfl | h := eq_or_ne l e.val
    · simpa [t] using And.intro hr hr1
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq h
    simpa only [t, Pi.zero_apply, Fin.insertNth_apply_succAbove] using hv a (Set.mem_univ _)
  have ht' : update t i 1 ∈ timeCube (m + 1) := by
    intro l _
    obtain rfl | h := eq_or_ne l i
    · simp
    rw [update_of_ne h]
    exact ht _ (Set.mem_univ _)
  have hlt (l) (hl : l ∈ S) : update t i 1 l < update t i 1 j := by
    rw [update_of_ne (show l ≠ i from fun h => hi (h ▸ hl))]
    refine (hsep l hl).trans_le ?_
    obtain rfl | h := eq_or_ne j i
    · rw [update_self]
      exact (ht _ (Set.mem_univ _)).2
    rw [update_of_ne h]
  have hprod : (∏ l ∈ Finset.univ.erase e.val, update t i 1 l) * t i = ∏ l, v l := by
    have h := prod_freeze t i
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e.val),
      update_of_ne (show e.val ≠ i from fun h => hi (h ▸ e.prop)),
      ← Finset.mul_prod_erase _ t (Finset.mem_univ e.val), mul_assoc] at h
    exact (mul_left_cancel₀ (ht e.val (Set.mem_univ _)).1.ne' h).trans
      (prod_erase_insertNth _ _ _)
  have h := mul_le_mul_of_nonneg_right (hb _ ht' (update_self _ _ _) j hj hlt)
    (ht i (Set.mem_univ _)).1.le
  rw [mul_assoc, hprod, mul_assoc C] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sqrt_freeze ht i j) hC)

end HTProof.Graph
