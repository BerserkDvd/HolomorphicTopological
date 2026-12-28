module

public import HTProof.Universal.GraphSplitDensity
public import HTProof.Universal.GraphFixedExterior

/-!
# Integrating a split collision at fixed exterior times

Layer U, statement U8(d). The marked estimate gives an integrable
majorant on the whole inner ratio cube, even at simultaneous collisions.
The exterior times are fixed and positive throughout.
-/

@[expose] public section

namespace HTProof.Graph.Split

open Complex MeasureTheory Filter Topology

variable {n m s r a b H T k : ℕ} {G : Graph (n + 1) (m + 1)}
  (S : G.Split s r (a + 1) b)
  {f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}
  {τ : Fin b → ℝ} {L : ℝ} {p : Fin a → ℝ}

noncomputable def splitFace
    (f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (a + 1)) (τ : Fin b → ℝ)
    (L : ℝ) (p : Fin a → ℝ) : ℂ :=
  (L : ℂ) ^ a * Grassmann.coeff Finset.univ (Grassmann.θ (S.ein e) *
    G.wD f q (S.mergeT (L • faceTimes e p) τ))

theorem splitFace_pos (e : Fin (a + 1)) (hτ : ∀ j, 0 < τ j)
    (hL : 0 < L) (hp : p ∈ timeCube a) : ∀ i, 0 < S.mergeT (L • faceTimes e p) τ i := by
  intro i
  unfold mergeT
  rcases S.edge i with j | j
  · exact mul_pos hL (faceTimes_pos e hp j)
  · exact hτ j

theorem continuousOn_splitFace (hg : G.Connected) (hf : IsTestData f)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (a + 1))
    (hτ : ∀ j, 0 < τ j) (hL : 0 < L) : ContinuousOn (S.splitFace f q e τ L) (timeCube a) := by
  have hc : Continuous fun p => S.mergeT (L • faceTimes e p) τ := by
    refine continuous_pi fun i => ?_
    unfold mergeT
    rcases S.edge i with j | j
    · exact (continuous_apply j).comp ((continuous_faceTimes e).const_smul L)
    · exact continuous_const
  intro p hp
  have h := (G.wD_diffAt hg hf q (S.splitFace_pos e hτ hL hp)
    (Finset.univ.erase (S.ein e))).continuousAt
  unfold splitFace
  simp only [Grassmann.coeff_univ_θ_mul_eq]
  exact (((h.comp (x := p) hc.continuousAt).const_mul _).const_mul _).continuousWithinAt

theorem prod_erase_split (e : Fin (a + 1)) (τ : Fin b → ℝ) (hL : 0 < L) (p : Fin a → ℝ) :
    ∏ i ∈ Finset.univ.erase (S.ein e), S.mergeT (L • faceTimes e p) τ i =
      L ^ a * (∏ i, faceTimes e p i) * (∏ j, τ j) := by
  let t := S.mergeT (L • faceTimes e p) τ
  apply mul_left_cancel₀ (show t (S.ein e) ≠ 0 by simp [t, faceTimes_same, hL.ne'])
  rw [Finset.mul_prod_erase _ _ (Finset.mem_univ _), S.prod_edge]
  simp only [t, mergeT_ein, mergeT_eout, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, faceTimes_same, pow_succ]
  ring

theorem splitFace_bound (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (a + 1)) (hτ : ∀ j, 0 < τ j) :
    ∃ B : (Fin a → ℝ) → ℝ, IntegrableOn B (timeCube a) ∧
      ∀ L : ℝ, 0 < L → L ≤ 1 → ∀ p ∈ timeCube a, ‖S.splitFace f q e τ L p‖ ≤ B p := by
  let M := 1 + ∑ j, τ j
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hτ j).le)
  have hP : 0 < ∏ j, τ j := Finset.prod_pos fun j _ => hτ j
  obtain ⟨C, hC, hb⟩ := G.interior_bound hg hd hf q (one_pos.trans_le hM) (S.ein e)
  let ρ := (-1 : ℝ) + 1 / (2 * ((a : ℝ) + 1))
  have hρ : -1 < ρ := lt_add_of_pos_right _ (by positivity)
  refine ⟨fun p => C / (∏ j, τ j) * ∏ j, p j ^ ρ,
    (integrableOn_prod_rpow_Ioc a hρ one_pos.le).const_mul _, fun L hL hL1 p hp => ?_⟩
  let t := S.mergeT (L • faceTimes e p) τ
  have htop (i) : t i ≤ M := by
    unfold t mergeT
    rcases S.edge i with j | j
    · have hj : faceTimes e p j ≤ 1 := by
        by_cases hj : j = e
        · simp [hj, faceTimes_same]
        obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [faceTimes_succAbove]
        exact (hp l (Set.mem_univ l)).2
      exact (mul_le_of_le_one_right hL.le hj).trans (hL1.trans hM)
    · exact (Finset.single_le_sum (f := τ) (fun j _ => (hτ j).le) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left one_pos.le)
  let σ := Tuple.sort t
  have hbound (i : Fin (a + 1)) :
      ‖S.splitFace f q e τ L p‖ * (∏ j, faceTimes e p j) ≤
        C / (∏ j, τ j) * Real.sqrt (faceTimes e p i) := by
    have h := hb t (S.splitFace_pos e hτ hL hp) htop σ (Tuple.monotone_sort t)
      (σ.symm (S.ein e)) (fun _ h1 h2 => False.elim (by omega)) (S.ein i)
    rw [σ.apply_symm_apply] at h
    simp only [t, S.prod_erase_split e τ hL, mergeT_ein, Pi.smul_apply, smul_eq_mul,
      faceTimes_same, mul_one, Real.sqrt_mul hL.le] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hP]
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hL)
    rw [splitFace, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL.le]
    convert h using 1 <;> ring
  have h := le_prod_rpow_of_forall_le_sqrt (norm_nonneg _) (div_nonneg hC hP.le)
    (faceTimes e p) (faceTimes_pos e hp) hbound
  rw [Fin.prod_univ_succAbove _ e] at h
  simpa only [faceTimes_same, faceTimes_succAbove, Real.one_rpow, one_mul] using h

/-- The limiting marked integrand. The response is only used at positive times. -/
noncomputable def limitFace
    (f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (a + 1)) (τ : Fin b → ℝ)
    (p : Fin a → ℝ) : ℂ :=
  (-1 : ℂ) ^ (S.ein e).val * S.collisionCoeff f q e (faceTimes e p) τ
    (Classical.epsilon (S.inner.IsResponse (faceTimes e p)))

theorem tendsto_splitFace (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (hl : S.inner.Laman H T) (hout : S.outer.Connected)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (a + 1)) (hτ : ∀ j, 0 < τ j)
    (hp : p ∈ timeCube a) :
    Tendsto (fun L => S.splitFace f q e τ L p) (𝓝[>] 0) (𝓝 (S.limitFace f q e τ p)) :=
  S.tendsto_marked_wD hg hd hf hl hout q e (faceTimes_pos e hp) hτ
    (Classical.epsilon_spec (S.inner.exists_response (hl.connected hd (Nat.succ_pos _))
      (faceTimes_pos e hp)))

theorem integrableOn_limitFace (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (hl : S.inner.Laman H T) (hout : S.outer.Connected)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (a + 1)) (hτ : ∀ j, 0 < τ j) :
    IntegrableOn (S.limitFace f q e τ) (timeCube a) := by
  obtain ⟨B, hB, hb⟩ := S.splitFace_bound hg hd hf q e hτ
  have ht (p) (hp : p ∈ timeCube a) := S.tendsto_splitFace hg hd hf hl hout q e hτ hp
  refine hB.mono' ?_ ((ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall fun p hp =>
    le_of_tendsto (ht p hp).norm ?_))
  · refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
      (f := fun L => S.splitFace f q e τ (if 0 < L then L else 1))
      (fun L => (S.continuousOn_splitFace hg hf q e hτ (by split <;> positivity)).aestronglyMeasurable
        measurableSet_timeCube)
      ((ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall fun p hp => ?_))
    exact (ht p hp).congr' (eventually_nhdsWithin_of_forall fun L hL => by
      simp only [ite_eq_left (show 0 < L from hL)])
  · filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with L hL
    exact hb L hL.1 hL.2 p hp

theorem tendsto_splitFace_integral (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (hl : S.inner.Laman H T) (hout : S.outer.Connected)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (a + 1)) (hτ : ∀ j, 0 < τ j) :
    Tendsto (fun L => ∫ p in timeCube a, S.splitFace f q e τ L p) (𝓝[>] 0)
      (𝓝 (∫ p in timeCube a, S.limitFace f q e τ p)) := by
  obtain ⟨B, hi, hb⟩ := S.splitFace_bound hg hd hf q e hτ
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hi
    ((ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall fun _ hp =>
      S.tendsto_splitFace hg hd hf hl hout q e hτ hp))
  · filter_upwards [self_mem_nhdsWithin] with L hL
    exact (S.continuousOn_splitFace hg hf q e hτ hL).aestronglyMeasurable measurableSet_timeCube
  · filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with L hL
    exact (ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall (hb L hL.1 hL.2))

end HTProof.Graph.Split
