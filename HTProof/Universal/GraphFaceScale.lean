module

public import HTProof.Analysis.CubeScale
public import HTProof.Universal.GraphBoxFaces
public import HTProof.Universal.GraphConverge

/-!
# The upper face on the unit cube

Layer U, towards U8(d). The pinned vertex costs at most one edge of the greedy tree.
Thus the last square root in the sector estimate carries the power τ of the original
graph. After scaling the face to the unit cube the other factors have a common
integrable bound, also when the face has dimension zero.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ} {a : Form (Fin n → Space H T) (PosDir n H T)}

/-- A single auxiliary edge can increase the rank by at most one. -/
theorem Graph.le_card_tree_add_one (G : Graph (n + 1) m) (A : Graph (n + 1) 1)
    (h : (G.append A).Connected) : n ≤ G.tree.card + 1 := by
  classical
  have hsub : (G.append A).tree ⊆ insert (Fin.last m)
      (G.tree.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩) := by
    intro e
    refine Fin.lastCases (by simp) (fun i hi => Finset.mem_insert_of_mem ?_) e
    exact Finset.mem_map.mpr ⟨i, (G.castAdd_mem_tree_append A i).mp hi, rfl⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rwa [Graph.card_tree _ h, Finset.card_map] at hc

/-- The exponent available for the lifted graph, after any reordering of the edges. -/
theorem Graph.tau_le_face_exponent (G : Graph n (m + 1)) (hG : G.Connected)
    (H T : ℕ) (v : Fin n) (σ : Equiv.Perm (Fin (m + 1))) :
    G.tau H T Finset.univ ≤ (m : ℤ) + ((H : ℤ) + T) *
      (((G.lift.permEdges σ).tree.card : ℤ) - (m + 1 : ℕ)) := by
  have hc := (G.lift.permEdges σ).le_card_tree_add_one (Graph.pin v)
    ((hG.lift_append_pin v).permEdges_append σ)
  have hci : (n : ℤ) ≤ ((G.lift.permEdges σ).tree.card : ℤ) + 1 := by exact_mod_cast hc
  have he : (G.edgeList Finset.univ).length = m + 1 := by simp [Graph.edgeList]
  rw [Graph.tau, Finset.card_univ, Fintype.card_fin, he]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hci (show (0 : ℤ) ≤ (H : ℤ) + T by omega)]

variable (G : Graph n (m + 1))

/-- The upper flux at time `L` pulled back to the unit face, including its Jacobian. -/
noncomputable def Graph.upperDensity (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin (m + 1) × Fin H) (L : ℝ) (e : Fin (m + 1)) (u : Fin m → ℝ) : ℂ :=
  L ^ m • Grassmann.coeff Finset.univ (Grassmann.θ e *
    G.wD a q (Fin.insertNth (α := fun _ => ℝ) e L (L • u)))

theorem Graph.upperFace_eq_integral (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin (m + 1) × Fin H) {L : ℝ} (hL : 0 < L) (e : Fin (m + 1)) :
    G.upperFace a q L e = ∫ u in timeCube m, G.upperDensity a q L e u :=
  setIntegral_cube_scale _ hL

/-- For any set of times on an upper face, before pulling back the measure. -/
theorem Graph.face_bound_wD (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Fin (m + 1)) (t : Fin (m + 1) → ℝ), (∀ i, 0 < t i) →
      (∀ i, t i ≤ t e) → t e ≤ 1 → ∀ i,
      ‖Grassmann.coeff Finset.univ (Grassmann.θ e * G.wD a q t)‖ *
          ∏ j ∈ Finset.univ.erase e, t j ≤
        C * (Real.sqrt (t i) * Real.sqrt (t e) ^ (G.tau H T Finset.univ - 1)) := by
  by_cases hs : ∀ S : Finset (Fin n), 2 ≤ S.card → 0 ≤ G.tau H T S
  · obtain ⟨v, henv⟩ := ha.exists_enveloped
    obtain ⟨C, hC0, hC⟩ := G.lift.face_bound_wA_scale (Graph.pin v) (hG.lift_append_pin v)
      (fun _ => one_pos) henv (G.tau_lift_nonneg hd hs) _ (G.tau_le_face_exponent hG H T v) q
    refine ⟨C, hC0, fun e t ht hmax hle i => ?_⟩
    rw [Grassmann.coeff_univ_θ_mul_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, G.wD_eq_wA]
    exact hC e t ht hmax hle i
  · push Not at hs
    obtain ⟨S, hS, hneg⟩ := hs
    refine ⟨0, le_rfl, fun e t ht _ _ i => ?_⟩
    simp [G.wD_eq_zero hd S hS hneg a q ht]

theorem insertNth_scale (e : Fin (m + 1)) (L : ℝ) (u : Fin m → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) e L (L • u) = L • faceTimes e u := by
  funext i
  refine Fin.succAboveCases e ?_ (fun j => ?_) i
  · simp [faceTimes_same, Fin.insertNth_apply_same]
  · simp [faceTimes_succAbove, Fin.insertNth_apply_succAbove]

/-- A common integrable majorant after removing the power of the overall scale.
In the geometric mean we keep all the times, including the fixed one. -/
theorem Graph.upperDensity_bound (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ B : (Fin m → ℝ) → ℝ, IntegrableOn B (timeCube m) volume ∧
      ∀ (L : ℝ), 0 < L → L ≤ 1 → ∀ e u, u ∈ timeCube m →
        ‖G.upperDensity a q L e u‖ ≤ B u * Real.sqrt L ^ G.tau H T Finset.univ := by
  obtain ⟨C, hC0, hC⟩ := G.face_bound_wD hG hd ha q
  let ρ : ℝ := -1 + 1 / (2 * ((m : ℝ) + 1))
  have hρ : -1 < ρ := lt_add_of_pos_right _ (by positivity)
  refine ⟨fun u => C * ∏ j, u j ^ ρ, (integrableOn_prod_rpow m hρ).const_mul C,
    fun L hL hL1 e u hu => ?_⟩
  have hp := faceTimes_pos e hu
  have hmax : ∀ i, faceTimes e u i ≤ faceTimes e u e := by
    rw [Fin.forall_iff_succAbove e]
    refine ⟨le_rfl, fun j => ?_⟩
    rw [faceTimes_succAbove, faceTimes_same]
    exact (hu j (Set.mem_univ j)).2
  have hprod : ∏ i, faceTimes e u i ^ ρ = ∏ j, u j ^ ρ := by
    rw [Fin.prod_univ_succAbove _ e]
    simp only [faceTimes_same, faceTimes_succAbove, Real.one_rpow, one_mul]
  have hr := Real.sqrt_pos.mpr hL
  rw [mul_right_comm, ← hprod]
  refine le_prod_rpow_of_forall_le_sqrt (norm_nonneg _)
    (mul_nonneg hC0 (zpow_pos hr _).le) _ hp fun i => ?_
  have h := hC e (L • faceTimes e u) (fun j => mul_pos hL (hp j))
    (fun j => mul_le_mul_of_nonneg_left (hmax j) hL.le)
    (by simp [faceTimes_same, hL1]) i
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, faceTimes_same, mul_one, Real.sqrt_mul hL.le] at h
  rw [Graph.upperDensity, insertNth_scale, norm_smul, Real.norm_of_nonneg (pow_nonneg hL.le _),
    mul_comm (L ^ m), mul_assoc,
    ← Finset.mul_prod_erase _ (faceTimes e u) (Finset.mem_univ e), faceTimes_same, one_mul]
  refine h.trans_eq ?_
  rw [zpow_sub₀ hr.ne', zpow_one]
  field_simp

open Filter Topology

/-- The upper flux is at most a constant times `(√L)^τ`, uniformly in the face. -/
theorem Graph.exists_norm_upperFace_le (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ 1 → ∀ e,
      ‖G.upperFace a q L e‖ ≤ C * Real.sqrt L ^ G.tau H T Finset.univ := by
  obtain ⟨B, hB, h⟩ := G.upperDensity_bound hG hd ha q
  refine ⟨∫ u in timeCube m, ‖B u‖, integral_nonneg (fun _ => norm_nonneg _),
    fun L hL hL1 e => ?_⟩
  rw [G.upperFace_eq_integral a q hL, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hB.norm.mul_const _) ?_
  refine (ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall fun u hu => ?_)
  exact (h L hL hL1 e u hu).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (zpow_pos (Real.sqrt_pos.mpr hL) _).le)

/-- Only Laman graphs can contribute a whole-graph collision. -/
theorem Graph.tendsto_upperFace_of_not_laman (hG : G.Connected) (hd : 0 < H + T)
    (ha : IsTestData a) (hn : ¬ G.Laman H T) (q : Fin k → Fin (m + 1) × Fin H)
    (e : Fin (m + 1)) :
    Tendsto (fun L => G.upperFace a q L e) (𝓝[>] 0) (𝓝 0) := by
  by_cases hs : ∀ S : Finset (Fin n), 2 ≤ S.card → 0 ≤ G.tau H T S
  · have hc : 2 ≤ (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have h := G.src_ne_tgt e
      omega
    have ht : 0 < G.tau H T Finset.univ :=
      (hs _ hc).lt_of_ne fun h => hn ⟨h.symm, hs⟩
    obtain ⟨C, -, hC⟩ := G.exists_norm_upperFace_le hG hd ha q
    have h := (((Real.continuous_sqrt.tendsto 0).zpow₀ _ (Or.inr ht.le)).const_mul C)
    rw [Real.sqrt_zero, zero_zpow _ ht.ne', mul_zero] at h
    refine squeeze_zero_norm' ?_ (h.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with L hL
    exact hC L hL.1 hL.2 e
  · push Not at hs
    obtain ⟨S, hS, hneg⟩ := hs
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)
    symm
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    rw [G.wD_eq_zero hd S hS hneg a q (insertNth_pos e hL fun j =>
      (hu j (Set.mem_univ j)).1), mul_zero, map_zero]

theorem Graph.aestronglyMeasurable_upperDensity (hG : G.Connected) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) {L : ℝ} (hL : 0 < L) (e : Fin (m + 1)) :
    AEStronglyMeasurable (G.upperDensity a q L e) (volume.restrict (timeCube m)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_timeCube
  intro u hu
  have hin : Continuous fun v : Fin m → ℝ =>
      Fin.insertNth (α := fun _ => ℝ) e L (L • v) :=
    Continuous.finInsertNth (A := fun _ => ℝ) e continuous_const
      (continuous_const_smul L)
  have hc := (G.wD_diffAt hG ha q (insertNth_pos e (show 0 < L from hL)
    (t' := L • u) (fun j => mul_pos hL (hu j (Set.mem_univ j)).1))
    (Finset.univ.erase e)).continuousAt
  change ContinuousWithinAt (fun v => G.upperDensity a q L e v) (timeCube m) u
  simp only [Graph.upperDensity, Grassmann.coeff_univ_θ_mul_eq]
  have hcomp := hc.comp (x := u) (f := fun v : Fin m → ℝ =>
    Fin.insertNth (α := fun _ => ℝ) e L (L • v)) hin.continuousAt
  exact ((hcomp.const_mul ((-1 : ℂ) ^ e.val)).const_smul (L ^ m)).continuousWithinAt

theorem Graph.integrableOn_of_upperDensity (hG : G.Connected) (hd : 0 < H + T)
    (ha : IsTestData a) (hl : G.Laman H T) (q : Fin k → Fin (m + 1) × Fin H)
    (e : Fin (m + 1)) (p : (Fin m → ℝ) → ℂ)
    (hp : ∀ u ∈ timeCube m, Tendsto (fun L => G.upperDensity a q L e u) (𝓝[>] 0) (𝓝 (p u))) :
    IntegrableOn p (timeCube m) := by
  obtain ⟨B, hB, h⟩ := G.upperDensity_bound hG hd ha q
  refine hB.mono' ?_ ((ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall fun u hu =>
    le_of_tendsto (hp u hu).norm ?_))
  · refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
      (f := fun L => G.upperDensity a q (if 0 < L then L else 1) e)
      (fun L => G.aestronglyMeasurable_upperDensity hG ha q (by split <;> positivity) e)
      ((ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall fun u hu => ?_))
    exact (hp u hu).congr' (eventually_nhdsWithin_of_forall fun L hL => by
      simp only [ite_eq_left (show 0 < L from hL)])
  · filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with L hL
    simpa only [hl.1, zpow_zero, mul_one] using h L hL.1 hL.2 e u hu

/-- For a Laman graph it suffices to identify the limit at each fixed ratio of times. -/
theorem Graph.tendsto_upperFace_of_density (hG : G.Connected) (hd : 0 < H + T)
    (ha : IsTestData a) (hl : G.Laman H T) (q : Fin k → Fin (m + 1) × Fin H)
    (e : Fin (m + 1)) (p : (Fin m → ℝ) → ℂ)
    (hp : ∀ u ∈ timeCube m, Tendsto (fun L => G.upperDensity a q L e u) (𝓝[>] 0) (𝓝 (p u))) :
    Tendsto (fun L => G.upperFace a q L e) (𝓝[>] 0) (𝓝 (∫ u in timeCube m, p u)) := by
  obtain ⟨B, hB, h⟩ := G.upperDensity_bound hG hd ha q
  refine Tendsto.congr' (f₁ := fun L => ∫ u in timeCube m, G.upperDensity a q L e u)
    (eventually_nhdsWithin_of_forall fun L hL => (G.upperFace_eq_integral a q hL e).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB
    ((ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall hp))
  · filter_upwards [self_mem_nhdsWithin] with L hL
    exact G.aestronglyMeasurable_upperDensity hG ha q hL e
  · filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with L hL
    refine (ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall fun u hu => ?_)
    simpa only [hl.1, zpow_zero, mul_one] using h L hL.1 hL.2 e u hu

end HTProof
