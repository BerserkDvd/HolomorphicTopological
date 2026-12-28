module

public import HTProof.Universal.IntrinsicInsertion

/-!
# Domination at each fixed exterior point

Section 7, U8(d). The integrable product bound on rays separates
into an exterior constant and an integrable power of each internal
ratio. This allows pointwise elimination of nonmaximal cuts before
integrating any exterior clocks.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology BoxTrace
open scoped Classical

variable {m : ℕ} {L : ℝ} {x y : Fin (m+1) → ℝ} {S : Finset (Fin (m+1))}
  {F : Fin (m+1) → ℝ → (Fin m → ℝ) → ℂ}

private theorem ray_power (hb : MarkedBound F L) (hv : Valid L x y) (e : Fin (m+1)) :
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

private theorem prod_integrable (I : Type) [Fintype I] {ρ : ℝ} (hρ : -1 < ρ) :
    IntegrableOn (fun t : I → ℝ => ∏ j, t j ^ ρ) (BoxTrace.cube I 1) volume := by
  have h1 : Integrable (fun x : ℝ => x ^ ρ) ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hρ)
  have h := Integrable.fintype_prod (ι := I) (f := fun _ (x : ℝ) => x ^ ρ)
    (μ := fun _ => (volume : Measure ℝ).restrict (Set.Ioc 0 1)) (fun _ => h1)
  rw [← Measure.restrict_pi_pi] at h
  rw [IntegrableOn, volume_pi]
  exact h

theorem sliced_zero (hb : MarkedBound F L)
    (hf : ∀ e a, 0 < a → a ≤ L → ContinuousOn (F e a) (BoxTrace.cube _ L))
    (hL : 0 < L) (hv : Valid L x y) (hx : zeros x = S)
    (hz : ∀ e ∈ S, ∀ u ∈ ratios x y e, Tendsto (fun a => ray F x e a u) (𝓝[>] 0) (𝓝 0))
    {τ : ↥(Sᶜ) → ℝ} (hτ : τ ∈ exterior S x y) :
    Tendsto (fun a => slicedInner F S a τ) (𝓝[>] 0) (𝓝 0) := by
  unfold slicedInner
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset ↥S)) (M := ℂ)]
  apply tendsto_finsetSum
  intro e _
  unfold slicedFace
  simp only [ray_mask e F hx]
  let I := ↥(S.erase e.val)
  let Q := BoxTrace.cube I 1
  let J := fun u : I → ℝ => joinTimes e (τ,u)
  have hm : MeasurableSet Q := measurableSet_region _ _
  have hj : Continuous J := by
    apply continuous_pi
    intro i
    simp only [J,joinTimes_apply]
    cases splitIndex e i <;> simp <;> fun_prop
  have hu (u) (h : u ∈ Q) : J u ∈ ratios x y e.val := by
    change (τ,u) ∈ joinTimes e ⁻¹' ratios x y e.val
    rw [joinTimes_preimage e hx]
    exact ⟨hτ,h⟩
  obtain ⟨C,hC⟩ := ray_power hb hv e.val
  let ρ := (-1 : ℝ) + 1 / (2 * ((m : ℝ) + 1))
  let B := C * ∏ i, τ i ^ ρ
  have hi := (prod_integrable I (ρ := ρ) (lt_add_of_pos_right _ (by positivity))).const_mul B
  have he (u : I → ℝ) : C * ∏ j, J u j ^ ρ = B * ∏ i, u i ^ ρ := by
    let σ := Equiv.ofBijective (splitIndex e) (splitIndex_bijective e)
    have hh := Equiv.prod_comp σ (fun j => Sum.elim τ u j ^ ρ)
    rw [Fintype.prod_sum_type] at hh
    simp only [B,J,joinTimes_apply,mul_assoc]
    exact congrArg (C * ·) hh
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict Q) (F := fun a u => ray F x e.val a (J u)) (f := fun _ => (0 : ℂ))
    _ (by
      filter_upwards [Ioc_mem_nhdsGT hL] with a ha
      have hco := (hf e.val a ha.1 ha.2).comp
        (continuous_rescale (x ∘ e.val.succAbove) a).continuousOn
        (fun _ h => rescale_mem hv ha.1 ha.2 h)
      exact ((hco.comp hj.continuousOn (fun _ h => hu _ h)).const_smul
        (∏ i, BoxTrace.factor (x ∘ e.val.succAbove) a i)).aestronglyMeasurable hm)
    (by
      filter_upwards [Ioc_mem_nhdsGT hL] with a ha
      filter_upwards [ae_restrict_mem hm] with u hh
      exact (hC a ha.1 ha.2 _ (hu u hh)).trans_eq (he u)) hi (by
      filter_upwards [ae_restrict_mem hm] with u hh using hz e.val e.prop _ (hu u hh))
  simpa only [integral_zero] using h

end HTProof.Graph.Defect.Intrinsic
end
