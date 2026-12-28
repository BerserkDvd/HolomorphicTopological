module

public import HTProof.Universal.GraphCornerBound
public import HTProof.Universal.GraphInsertClosed
public import HTProof.Analysis.BoxResidue

/-!
# Projective Stokes by the mixed corners

Layer U, statement U7. Use the plane-wave form directly, with a unit
upper time. At positive cutoff the mixed corners sum to zero. At zero
cutoff the upper faces of each marked form are absolutely integrable.
These are the face integrals used in the box trace argument.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology BoxTrace Function

variable {n m H T k : ℕ} (G : Graph (n + 1) (m + 1))

theorem mixed_corners_zero (hg : G.Connected) (T : ℕ)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) {ε L : ℝ} (hε : 0 < ε) (hle : ε ≤ L) :
    ∑ i, ∑ j, (G.omegaD T lam z q).corner ε L ε i j = 0 :=
  Form.sum_corner_lower _ _ _ hle
    (fun _ ht => G.omegaD_diffAt T hg lam z q (fun i => hε.trans_le (ht.1 i)))
    (fun _ ht => G.omegaD_closed T hg lam z q (fun i => hε.trans_le (ht.1 i)))

/-- Freezing the upper coordinate at one can only decrease the
majorant. The other fixed coordinate c can be arbitrarily small. -/
theorem integrable_corner_coeff (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (i j : Fin (m + 1))
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (K : Finset (Fin (m + 1))) :
    IntegrableOn (fun u : Fin m → ℝ => Grassmann.coeff K
      (G.omegaD T lam z q (update (j.insertNth c u) i 1))) (cube _ 1) := by
  let ρ : ℝ := -1 + 1 / (2 * ((m : ℝ) + 1))
  have hρ : -1 < ρ := by unfold ρ; exact lt_add_of_pos_right _ (by positivity)
  have hρ' : ρ ≤ 0 := by
    have : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    unfold ρ
    linarith [one_div_le_one_div_of_le zero_lt_one this]
  let t := fun u : Fin m → ℝ => Fin.insertNth (α := fun _ => ℝ) j c u
  have ht {u} (hu : u ∈ cube (Fin m) 1) : t u ∈ timeCube (m + 1) := by
    intro e _
    obtain rfl | h := eq_or_ne e j
    · simpa [t] using And.intro hc hc1
    obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq h
    simpa only [t, Pi.zero_apply, Fin.insertNth_apply_succAbove] using hu v (Set.mem_univ _)
  have hu' {u} (hu : u ∈ cube (Fin m) 1) : update (t u) i 1 ∈ timeCube (m + 1) := by
    intro e _
    by_cases he : e = i
    · subst e
      simp
    rw [update_of_ne he]
    exact ht hu _ (Set.mem_univ _)
  have hcont : Continuous (fun u => update (t u) i 1) :=
    (Continuous.finInsertNth (A := fun _ => ℝ) j continuous_const continuous_id).update i
      continuous_const
  obtain ⟨C,hC,hb⟩ := G.all_coeff_bound hg hs lam z q K
  have hi := (integrableOn_prod_rpow_Ioc m hρ zero_le_one).const_mul (C * c ^ ρ)
  refine hi.mono' ?_ ((ae_restrict_iff' (measurableSet_region _ _)).mpr
    (.of_forall fun u hu => ?_))
  · apply ContinuousOn.aestronglyMeasurable _ (measurableSet_region _ _)
    intro u hu
    have hx := (G.omegaD_diffAt T hg lam z q (fun e => (hu' hu e (Set.mem_univ _)).1)
      K).continuousAt
    exact (hx.comp (x := u) hcont.continuousAt).continuousWithinAt
  · have hp (e) := ht hu e (Set.mem_univ _)
    refine (hb _ (hu' hu)).trans ?_
    have hprod : ∏ e, (update (t u) i 1 e) ^ ρ ≤ ∏ e, t u e ^ ρ := by
      refine Finset.prod_le_prod₀ (fun e _ => Real.rpow_nonneg (hu' hu e (Set.mem_univ _)).1.le _)
        fun e _ => Real.rpow_le_rpow_of_nonpos (hp e).1 ?_ hρ'
      by_cases he : e = i
      · subst e
        rw [update_self]
        exact (hp _).2
      rw [update_of_ne he]
    rw [Fin.prod_univ_succAbove (fun e => t u e ^ ρ) j] at hprod
    simp only [t, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hprod
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod hC

theorem corner_faceIntegrable (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (i : Fin (m + 1)) :
    FaceIntegrable 1 (face ((G.omegaD T lam z q).onSide i 1)) := by
  intro j c hc hc1
  let w := G.omegaD T lam z q
  let L : Grassmann (Fin (m + 1)) →ₗ[ℂ] ℂ :=
    Grassmann.coeff Finset.univ ∘ₗ LinearMap.mulLeft ℂ (Grassmann.θ j) ∘ₗ
      LinearMap.mulLeft ℂ (Grassmann.θ i)
  let t := fun u : Fin m → ℝ => update (j.insertNth (α := fun _ => ℝ) c u) i 1
  have he : face (w.onSide i 1) j c = fun u => ∑ K,
      Grassmann.coeff K (w (t u)) * L (Grassmann.monomial K) := by
    funext u
    change L (w (t u)) = _
    conv_lhs => rw [Form.eq_sum_coeff w (t u)]
    simp only [map_sum, map_smul, smul_eq_mul, Form.coeff]
  rw [he]
  exact integrable_finsetSum _ fun K _ =>
    (G.integrable_corner_coeff hg hs lam z q i j hc hc1 K).mul_const _

end HTProof.Graph
