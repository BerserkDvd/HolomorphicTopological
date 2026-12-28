module

public import HTProof.Universal.GraphCornerTight
public import HTProof.Universal.GraphCornerRay
public import HTProof.Universal.GraphCritical

/-!
# Strict rank and transfer of the lower mark

Layer U, statement U7. At a nonmaximal collision we can either use a
strict rank inequality or replace the lower mark by an exterior edge
of the same tight subgraph. In either case the square root on the left
of the estimate is bounded below independently of the collision scale.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Grassmann

variable {n m H T k : ℕ} (G : Graph (n + 1) (m + 1))
  {S : Finset (Fin (m + 1))} {e f : Fin (m + 1)}

theorem gap_of_not_critical_plane (hd : 0 < H + T) (hs : G.Sparse H T)
    (hc : ¬G.Critical H T S)
    (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1))
    (hj : j.val = (σ.symm e).val + 1) (hp : ∀ i, σ i ∈ S ↔ i.val < j.val) :
    (G.permEdges σ).RankGap (H + T) (σ.symm e) j := by
  intro N hN hNj
  obtain rfl : j.val = N := by omega
  by_contra! hlt
  have hs' : (G.permEdges σ).Sparse H T := by
    intro D hD
    rw [tau_permEdges]
    exact hs D hD
  obtain ⟨D, hD, hτ, hsub, hall⟩ :=
    ((G.permEdges σ).rank_and_critical hs' j.val (by omega) j.isLt.le).2 hd hlt
  rw [tau_permEdges] at hτ
  have hed (i) : i ∈ ((G.permEdges σ).edgeList D).toFinset ↔
      σ i ∈ (G.edgeList D).toFinset := by
    simp only [List.mem_toFinset, mem_edgeList, permEdges, Function.comp_apply]
  apply hc
  refine ⟨D,hD,hτ,?_,?_⟩
  · intro i hi
    obtain ⟨l,rfl⟩ := σ.surjective i
    exact (hed l).mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp l).mp hi⟩))
  · intro hd' i hi
    obtain ⟨l,rfl⟩ := σ.surjective i
    exact (hp l).mpr (Finset.mem_filter.mp (hall hd' ((hed l).mpr hi))).2

theorem corner_gap_bound (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (i f : Fin (m + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ timeCube (m + 1),
      ∀ σ : Equiv.Perm (Fin (m + 1)), Monotone (t ∘ σ) → ∀ l,
      (G.permEdges σ).RankGap (H + T) (σ.symm f) l → ∀ j,
      ‖cornerCoeff i f (G.omegaD T lam z q t)‖ * (∏ k ∈ Finset.univ.erase f, t k) *
        Real.sqrt (t (σ l)) ≤ C * Real.sqrt (t j) := by
  obtain ⟨C,hC,h⟩ := G.marked_linear_gap hg hs lam z q f (cornerCoeff i f)
    (cornerCoeff_monomial i f)
  refine ⟨C,hC,fun t ht σ hm l hl j => ?_⟩
  have hp := (ht f (Set.mem_univ _)).1
  have hb := h t ht σ hm f l hl j
  rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr hp), mul_assoc C, mul_assoc (Real.sqrt (t j)),
    Real.mul_self_sqrt hp.le, ← Finset.mul_prod_erase _ t (Finset.mem_univ f)] at hb
  apply le_of_mul_le_mul_right _ hp
  convert hb using 1 <;> ring

theorem corner_mark_choice (hg : G.Connected) (hs : G.Sparse H T)
    (he : e ∈ S) (hc : ¬G.MaximalTight H T S)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (i : Fin (m + 1)) :
    ∃ f, ((f = e ∧ ¬G.Critical H T S) ∨ f ∉ S) ∧
      ∀ t : Fin (m + 1) → ℝ, (∀ j, 0 < t j) →
      ‖cornerCoeff i f (G.omegaD T lam z q t)‖ * (∏ j ∈ Finset.univ.erase f, t j) =
      ‖cornerCoeff i e (G.omegaD T lam z q t)‖ * (∏ j ∈ Finset.univ.erase e, t j) := by
  by_cases h : G.Critical H T S
  case neg => exact ⟨e,Or.inl ⟨rfl,h⟩,fun _ _ => rfl⟩
  have hex : ∃ D, 2 ≤ Finset.card D ∧ G.tau H T D = 0 ∧ S ⊆ (G.edgeList D).toFinset ∧
      ¬ (G.edgeList D).toFinset ⊆ S := by
    by_contra! hmax
    obtain ⟨C,hC,hτ,hsub,_⟩ := h
    exact hc ⟨hs,⟨e,he⟩,⟨C,hC,hτ,hsub.antisymm (hmax C hC hτ hsub)⟩,hmax⟩
  obtain ⟨D,hD,hτ,hsub,hbad⟩ := hex
  obtain ⟨f,hf,hout⟩ := Finset.not_subset.mp hbad
  refine ⟨f,Or.inr hout,fun t ht => ?_⟩
  have hm := G.tight_omegaD hg hD hτ (List.mem_toFinset.mp hf)
    (List.mem_toFinset.mp (hsub he)) lam z q ht
  have hn := congrArg (fun w => ‖coeff Finset.univ (θ i * w)‖) hm
  simp only [mul_smul_comm, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (ht _).le] at hn
  simp only [cornerCoeff_apply, norm_neg]
  apply mul_left_cancel₀ (mul_pos (ht f) (ht e)).ne'
  rw [show ∀ (A B : ℝ), t f * t e * (A * B) = (t e * A) * (t f * B) by intros; ring,
    Finset.mul_prod_erase _ t (Finset.mem_univ f), hn,
    show ∀ (A B : ℝ), t f * t e * (A * B) = (t f * A) * (t e * B) by intros; ring,
    Finset.mul_prod_erase _ t (Finset.mem_univ e)]

end HTProof.Graph
