module

public import HTProof.Analysis.BoxRescale
public import HTProof.Analysis.ProductPowers

/-!
# An integrable majorant for the faces of a shrinking box

Layer A: no graph and no field appears here. The notation is that of `HTProof.BoxTrace`: `F e c u`
is the flux through the face `t_e = c` of a box in `m + 1` variables, at the point with the other
coordinates `u`. Let the variables in a set `S` go to zero with a common scale `r`, the others being
fixed, and pull the variables in `S` back to the unit box.

* `BoxTrace.MarkedBound F L`: `|F e c u| ∏ u_j √c` is at most a constant times `√t_i` for every
  coordinate `t_i` of the point, including `t_e = c`.
* `BoxTrace.ray_bound`: under this condition the faces in the pulled back variables have an
  integrable majorant which does not depend on `r`.
* `BoxTrace.tendsto_inner_of_ray`: so pointwise limits suffice for the limit of the integrals over
  the faces in `S`.
-/

@[expose] public section

namespace HTProof

open MeasureTheory Filter Topology BoxTrace

variable {m : ℕ}

/-- The product of all coordinates but one, for a point on the face of this coordinate. -/
theorem prod_erase_insertNth (e₀ : Fin (m + 1)) (c : ℝ) (t' : Fin m → ℝ) :
    ∏ e ∈ Finset.univ.erase e₀, Fin.insertNth (α := fun _ => ℝ) e₀ c t' e = ∏ j, t' j := by
  have h : Finset.univ.erase e₀
      = Finset.univ.map ⟨e₀.succAbove, Fin.succAbove_right_injective⟩ := by
    ext e
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Function.Embedding.coeFn_mk, true_and]
    exact Fin.exists_succAbove_eq_iff.symm
  rw [h, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk, Fin.insertNth_apply_succAbove]

/-- The coordinates of a point on a face are positive if the fixed one and the others are. -/
theorem insertNth_pos (e₀ : Fin (m + 1)) {L : ℝ} (hL : 0 < L) {t' : Fin m → ℝ}
    (ht' : ∀ j, 0 < t' j) : ∀ e, 0 < Fin.insertNth (α := fun _ => ℝ) e₀ L t' e := by
  rw [Fin.forall_iff_succAbove e₀]
  refine ⟨by rw [Fin.insertNth_apply_same]; exact hL, fun j => ?_⟩
  rw [Fin.insertNth_apply_succAbove]
  exact ht' j

variable {L : ℝ} {x y : Fin (m + 1) → ℝ} {e : Fin (m + 1)}

/-- The pulled back variables lie in a fixed cube. -/
theorem BoxTrace.ratios_subset (hv : Valid L x y) (e : Fin (m + 1)) :
    ratios x y e ⊆ cube (Fin m) (max L 1) := by
  intro u hu j hj
  refine ⟨(hv _).1.trans_lt (hu j hj).1, (hu j hj).2.trans ?_⟩
  unfold shrink
  split
  · exact le_max_right _ _
  · exact (hv _).2.2.trans (le_max_left _ _)

/-- The original variables lie in the cube `(0, L]^m`, if the scale is at most `L`. -/
theorem BoxTrace.rescale_mem (hv : Valid L x y) {r : ℝ} (hr : 0 < r) (hrL : r ≤ L)
    {u : Fin m → ℝ} (hu : u ∈ ratios x y e) :
    rescale (x ∘ e.succAbove) r u ∈ cube (Fin m) L := by
  have ht := (rescale_iff (a := x ∘ e.succAbove) (b := y ∘ e.succAbove) hr u).mpr hu
  intro i hi
  refine ⟨(hv _).1.trans_lt (ht i hi).1, (ht i hi).2.trans ?_⟩
  unfold shrink
  split
  · exact hrL
  · exact (hv _).2.2

/-- The Jacobian of the scaling is absorbed by the product of the variables. -/
theorem BoxTrace.norm_ray_prod (F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ)
    (x : Fin (m + 1) → ℝ) (e : Fin (m + 1)) {r : ℝ} (hr : 0 < r) (u : Fin m → ℝ) :
    ‖ray F x e r u‖ * ∏ j, u j =
      ‖F e r (rescale (x ∘ e.succAbove) r u)‖ *
        ∏ j, rescale (x ∘ e.succAbove) r u j := by
  rw [ray, norm_smul, Real.norm_of_nonneg
    (Finset.prod_nonneg fun j _ => (factor_pos _ hr j).le)]
  simp only [rescale, Finset.prod_mul_distrib]
  ring

namespace BoxTrace

variable (F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ)

/-- The common estimate for a marked variable in a sum of lower faces. -/
def MarkedBound (L : ℝ) : Prop :=
  ∀ e, ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ), 0 < c → c ≤ L → ∀ u ∈ cube (Fin m) L,
    ∀ i : Fin (m + 1), ‖F e c u‖ * (∏ j, u j) * Real.sqrt c ≤
      C * Real.sqrt (Fin.insertNth (α := fun _ => ℝ) e c u i)

/-- **An explicit majorant** for the pulled back faces at all scales: a product of powers of the
ratios with exponents greater than `-1`. -/
theorem ray_power (hb : MarkedBound F L) (hv : Valid L x y) (e : Fin (m+1)) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ L → ∀ u ∈ ratios x y e, ‖ray F x e r u‖ ≤
      C * ∏ j, u j ^ (-1 + 1 / (2 * ((m : ℝ) + 1))) := by
  obtain ⟨C, hC, hb⟩ := hb e
  obtain ⟨η, hη, hη1, hηx⟩ := hv.exists_floor
  have hηs := Real.sqrt_pos.mpr hη
  refine ⟨C / Real.sqrt η,fun r hr hrL u hu => ?_⟩
  let v := rescale (x ∘ e.succAbove) r u
  let U := Fin.insertNth (α := fun _ => ℝ) e 1 u
  have hu0 : ∀ j, 0 < u j := fun j => (ratios_subset hv e hu j (Set.mem_univ _)).1
  have hU : ∀ i, 0 < U i := insertNth_pos e one_pos hu0
  have hface := hb r hr hrL v (rescale_mem hv hr hrL hu)
  have hs := Real.sqrt_pos.mpr hr
  have hbase : ‖ray F x e r u‖ * (∏ j, u j) ≤ C := by
    rw [norm_ray_prod _ _ _ hr]
    apply le_of_mul_le_mul_right _ hs
    simpa only [Fin.insertNth_apply_same] using hface e
  have hbound (i : Fin (m + 1)) :
      ‖ray F x e r u‖ * (∏ j, u j) ≤ C / Real.sqrt η * Real.sqrt (U i) := by
    by_cases hi : η ≤ U i
    · exact hbase.trans (by rw [div_mul_eq_mul_div, le_div_iff₀ hηs]
                            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) hC)
    have hne : i ≠ e := by
      rintro rfl
      simp [U, hη1] at hi
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    have huj : U (e.succAbove j) = u j := Fin.insertNth_apply_succAbove _ _ _ _
    have hx : x (e.succAbove j) = 0 := by
      by_contra hx
      exact hi ((hηx _ hx).trans ((hu j (Set.mem_univ _)).1.le.trans_eq huj.symm))
    have hvj : v j = r * u j := by simp [v, rescale, BoxTrace.factor, hx]
    have h := hface (e.succAbove j)
    rw [Fin.insertNth_apply_succAbove, hvj, Real.sqrt_mul hr.le, ← mul_assoc,
      mul_right_comm C] at h
    rw [huj, norm_ray_prod _ _ _ hr]
    refine le_trans (le_of_mul_le_mul_right h hs) (mul_le_mul_of_nonneg_right ?_
      (Real.sqrt_nonneg _))
    exact le_div_iff₀ hηs |>.mpr (mul_le_of_le_one_right hC (by simpa using Real.sqrt_le_sqrt hη1))
  have hp : ∏ i, U i = ∏ j, u j := by
    rw [Fin.prod_univ_succAbove _ e]
    simp only [U, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, one_mul]
  have h := le_prod_rpow_of_forall_le_sqrt (norm_nonneg _) (div_nonneg hC hηs.le)
    U hU (fun i => hp.symm ▸ hbound i)
  rw [Fin.prod_univ_succAbove _ e] at h
  simpa only [U, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Real.one_rpow, one_mul]
    using h

/-- **One integrable majorant** for the pulled back faces at all scales. -/
theorem ray_bound (hb : MarkedBound F L) (hL : 0 < L) (hv : Valid L x y) (e : Fin (m + 1)) :
    ∃ B : (Fin m → ℝ) → ℝ, IntegrableOn B (ratios x y e) ∧
      ∀ r : ℝ, 0 < r → r ≤ L → ∀ u ∈ ratios x y e, ‖ray F x e r u‖ ≤ B u := by
  obtain ⟨C, hC⟩ := ray_power F hb hv e
  exact ⟨fun u => C * ∏ j, u j ^ (-1 + 1 / (2 * ((m : ℝ) + 1))),
    ((integrableOn_prod_rpow_Ioc m (lt_add_of_pos_right _ (by positivity))
      (hL.le.trans (le_max_left L 1))).mono_set (ratios_subset hv e)).const_mul _, hC⟩

/-- **Pointwise limits suffice**: if the pulled back faces converge at every point, the sum of their
integrals converges to the sum of the integrals of the limits. -/
theorem tendsto_inner_of_ray (hb : MarkedBound F L)
    (hcont : ∀ e r, 0 < r → r ≤ L → ContinuousOn (F e r) (cube _ L))
    (hL : 0 < L) (hv : Valid L x y)
    (p : Fin (m + 1) → (Fin m → ℝ) → ℂ)
    (hp : ∀ e ∈ zeros x, ∀ u ∈ ratios x y e,
      Tendsto (fun r => ray F x e r u) (𝓝[>] 0) (𝓝 (p e u))) :
    Tendsto (inner F x y) (𝓝[>] 0)
      (𝓝 (∑ e ∈ zeros x, ∫ u in ratios x y e, p e u)) := by
  refine Tendsto.congr' (f₁ := fun r =>
    ∑ e ∈ zeros x, ∫ u in ratios x y e, ray F x e r u)
    (eventually_nhdsWithin_of_forall fun r hr => (inner_eq _ x y hr).symm) ?_
  refine tendsto_finsetSum _ fun e he => ?_
  obtain ⟨B, hi, hb⟩ := ray_bound F hb hL hv e
  have hm : MeasurableSet (ratios x y e) := measurableSet_region _ _
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hi
    ((ae_restrict_iff' hm).mpr (.of_forall (hp e he)))
  · filter_upwards [Ioc_mem_nhdsGT hL] with r hr
    refine ContinuousOn.aestronglyMeasurable ?_ hm
    exact ((hcont e r hr.1 hr.2).comp (continuous_rescale (x ∘ e.succAbove) r).continuousOn
      (fun _ hu => rescale_mem hv hr.1 hr.2 hu)).const_smul (∏ i, factor (x ∘ e.succAbove) r i)
  · filter_upwards [Ioc_mem_nhdsGT hL] with r hr
    exact (ae_restrict_iff' hm).mpr (.of_forall (hb r hr.1 hr.2))

end BoxTrace

end HTProof
