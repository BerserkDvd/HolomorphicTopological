module

public import HTProof.Universal.GraphCornerTrace

/-!
# The upper edge cannot belong to the collapsing set

Layer U, statement U7. When the dummy time of a fixed upper edge
is integrated from zero to r, it is at most the marked time r.
Exchange their roles in the bound. The resulting majorant does not
depend on r and is integrable on the unit cube.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology BoxTrace Function

variable {n m H T k : ℕ} (G : Graph (n + 1) (m + 1))

theorem all_linear_bound (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (L : Grassmann (Fin (m + 1)) →ₗ[ℂ] ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ timeCube (m + 1),
      ‖L (G.omegaD T lam z q t)‖ ≤
        C * ∏ i, t i ^ (-1 + 1 / (2 * ((m : ℝ) + 1))) := by
  choose A hA h using G.all_coeff_bound hg hs lam z q
  refine ⟨∑ K, A K * ‖L (Grassmann.monomial K)‖,
    Finset.sum_nonneg fun K _ => mul_nonneg (hA K) (norm_nonneg _), fun t ht => ?_⟩
  rw [Form.eq_sum_coeff (G.omegaD T lam z q) t, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun K _ => ?_)
  rw [map_smul, norm_smul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h K t ht) (norm_nonneg _)

theorem bound_corner_shrink (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (j : Fin (m + 1)) (v : Fin m) :
    ∃ F : (Fin m → ℝ) → ℝ, IntegrableOn F (cube _ 1) ∧
      ∀ u ∈ cube (Fin m) 1, ∀ r, u v ≤ r → r ≤ 1 →
        ‖face ((G.omegaD T lam z q).onSide (j.succAbove v) 1) j r u‖ ≤ F u := by
  let ρ : ℝ := -1 + 1 / (2 * ((m : ℝ) + 1))
  have hρ : -1 < ρ := lt_add_of_pos_right _ (by positivity)
  have hρ' : ρ ≤ 0 := by
    have : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    unfold ρ
    linarith [one_div_le_one_div_of_le zero_lt_one this]
  let L : Grassmann (Fin (m + 1)) →ₗ[ℂ] ℂ :=
    Grassmann.coeff Finset.univ ∘ₗ LinearMap.mulLeft ℂ (Grassmann.θ j) ∘ₗ
      LinearMap.mulLeft ℂ (Grassmann.θ (j.succAbove v))
  obtain ⟨C,hC,hb⟩ := G.all_linear_bound hg hs lam z q L
  refine ⟨_, (integrableOn_prod_rpow_Ioc m hρ zero_le_one).const_mul C, ?_⟩
  intro u hu r hr hr1
  let t := update (j.insertNth (α := fun _ => ℝ) r u) (j.succAbove v) 1
  have h0 (i) : 0 < u i := (hu i (Set.mem_univ _)).1
  have hj : t j = r := by
    unfold t
    rw [update_of_ne (j.succAbove_ne v).symm, Fin.insertNth_apply_same]
  have hv : t (j.succAbove v) = 1 := update_self _ _ _
  have hu' (i : Fin m) (h : i ≠ v) : t (j.succAbove i) = u i := by
    unfold t
    rw [update_of_ne (Fin.succAbove_right_injective.ne h), Fin.insertNth_apply_succAbove]
  have ht : t ∈ timeCube (m + 1) := by
    intro e _
    by_cases h : e = j
    · subst e
      rw [hj]
      exact ⟨(h0 v).trans_le hr, hr1⟩
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq h
    by_cases hi : i = v
    · subst i
      simp [hv]
    rw [hu' i hi]
    exact hu _ (Set.mem_univ _)
  refine (hb t ht).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [Fin.prod_univ_succAbove _ j, hj,
    ← Finset.mul_prod_erase _ (fun i => t (j.succAbove i) ^ ρ) (Finset.mem_univ v),
    ← Finset.mul_prod_erase _ (fun i => u i ^ ρ) (Finset.mem_univ v), hv, Real.one_rpow, one_mul]
  have hprod : (∏ i ∈ Finset.univ.erase v, t (j.succAbove i) ^ ρ) =
      ∏ i ∈ Finset.univ.erase v, u i ^ ρ := Finset.prod_congr rfl fun i hi => by
    rw [hu' i (Finset.mem_erase.mp hi).1]
  rw [hprod]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (h0 _) hr hρ')
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (h0 i).le _)

theorem tendsto_inner_of_upper_mem (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (i : Fin (m + 1))
    {a b : Fin (m + 1) → ℝ} (hv : Valid 1 a b) (hi : i ∈ zeros a) :
    Tendsto (BoxTrace.inner (face ((G.omegaD T lam z q).onSide i 1)) a b) (𝓝[>] 0) (𝓝 0) := by
  unfold BoxTrace.inner
  have hz : (0 : ℂ) = ∑ _j ∈ zeros a, (0 : ℂ) := by simp
  rw [hz]
  refine tendsto_finsetSum _ fun j _ => ?_
  by_cases he : i = j
  · subst i
    simp [face, Form.onSide, ← mul_assoc, Grassmann.θ_mul_self]
  obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq he
  obtain ⟨F,hF,hb⟩ := G.bound_corner_shrink hg hs lam z q j v
  have heq (r) : (shrink a b r ∘ j.succAbove) v = r := ite_eq_left ((mem_zeros _).mp hi)
  have hvalid : ∀ᶠ r in 𝓝[>] (0 : ℝ), Valid 1 (a ∘ j.succAbove) (shrink a b r ∘ j.succAbove) :=
    hv.shrink.mono fun _ h j => h _
  refine squeeze_zero_norm' ?_ (integral_vanish hF (fun _ => a ∘ j.succAbove)
    (fun r => shrink a b r ∘ j.succAbove) hvalid v heq)
  filter_upwards [hvalid, Ioc_mem_nhdsGT zero_lt_one] with r h hr
  refine norm_integral_le_of_norm_le (hF.mono_set h.subset)
    ((ae_restrict_iff' (measurableSet_region _ _)).mpr (.of_forall fun u hu => ?_))
  exact hb u (h.subset hu) r ((hu v (Set.mem_univ _)).2.trans_eq (heq r)) hr.2

end HTProof.Graph
