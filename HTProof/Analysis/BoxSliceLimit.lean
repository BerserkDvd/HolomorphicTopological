module

public import HTProof.Analysis.BoxMajorant
public import HTProof.Analysis.BoxSlices

/-!
# Limits of integrals over faces of a box, at fixed values of the other variables

Layer A, for statement U8(d) of `SPEC.md`. Let `F e a u` be functions on the faces of a box in `m+1`
variables, and let the variables in a set `S` go to zero with a common scale `a`, while the other
variables have fixed positive values `τ`. The function `slicedInner` is the sum over `e` in `S` of
the integrals of `F` over the face where the variable `e` is `a`, over the ratios of the other
variables in `S`.

* `integrableOn_of_slices`: if this sum has a limit for all `τ`, and the functions have an
  integrable bound which does not depend on `a`, the limit is an integrable function of `τ` on the
  whole box.
* `sliced_zero`: the limit is zero if the functions satisfy the bound `MarkedBound`, are continuous
  on the faces, and tend to zero at every point after the rescaling.
-/

@[expose] public section

namespace HTProof.BoxTrace

open MeasureTheory Filter Topology

variable {m : ℕ} {S : Finset (Fin (m + 1))} {L : ℝ}

/-- An integrable function on a cube is integrable as a function of the variables in `S` and of the
others. -/
theorem join_cube_integrable (e : ↥S) {B : (Fin m → ℝ) → ℝ}
    (hi : IntegrableOn B (cube _ (max L 1))) :
    Integrable (B ∘ joinTimes e)
      ((volume.restrict (cube _ L)).prod (volume.restrict (cube _ 1))) := by
  rw [Measure.prod_restrict]
  refine ((joinTimes_preserving e).integrableOn_comp_preimage
    (joinTimes e).measurableEmbedding |>.mpr hi).mono_set ?_
  rintro ⟨t,u⟩ ⟨ht,hu⟩ j _
  rw [joinTimes_apply]
  rcases splitIndex e j with i | i
  · exact ⟨(ht i (Set.mem_univ _)).1, (ht i (Set.mem_univ _)).2.trans (le_max_left _ _)⟩
  · exact ⟨(hu i (Set.mem_univ _)).1, (hu i (Set.mem_univ _)).2.trans (le_max_right _ _)⟩

/-- **The limit is integrable** if the functions have an integrable bound which does not depend on
the scale. -/
theorem integrableOn_of_slices (F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ) (hL : 0 < L)
    (hdom : ∀ e : ↥S, ∃ B : (Fin m → ℝ) → ℝ, IntegrableOn B (cube _ (max L 1)) ∧
      ∀ x y, Valid L x y → zeros x = S → ∀ r : ℝ, 0 < r → r ≤ L →
        (∀ i ∉ S, r ≤ x i) → IntegrableOn (ray F x e.val r) (ratios x y e.val) ∧
        ∀ u ∈ ratios x y e.val, ‖ray F x e.val r u‖ ≤ B u)
    (d : Density S) (hs : ∀ t ∈ cube _ L,
      Tendsto (fun r => slicedInner F S r t) (𝓝[>] 0) (𝓝 (d t))) :
    IntegrableOn d (cube _ L) := by
  choose B hi hb using hdom
  let b := fun (e : ↥S) (t : ↥(Sᶜ) → ℝ) =>
    ∫ u in cube (↥(S.erase e.val)) 1, B e (joinTimes e (t,u))
  have hb' (e : ↥S) := join_cube_integrable e (hi e)
  have hbi (e : ↥S) : IntegrableOn (b e) (cube _ L) := (hb' e).integral_prod_left
  let x (r : ℝ) := fun i => if i ∈ S then (0 : ℝ) else r
  let y := fun _ : Fin (m + 1) => L
  have hx {r : ℝ} (hr : 0 < r) : zeros (x r) = S := by
    ext i
    by_cases h : i ∈ S <;> simp [mem_zeros,x,h,hr.ne']
  have hv {r : ℝ} (hr : r ∈ Set.Ioo 0 L) : Valid L (x r) y := by
    intro i
    by_cases h : i ∈ S
    · simpa only [x,y,ite_eq_left h] using And.intro (le_refl (0 : ℝ)) (And.intro hL le_rfl)
    · exact by simpa only [x,y,ite_eq_right h] using And.intro hr.1.le (And.intro hr.2 le_rfl)
  have hm (r : ℝ) : MeasurableSet (exterior S (x r) y) := measurableSet_region _ _
  have he {t : ↥(Sᶜ) → ℝ} (ht : t ∈ cube _ L) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), t ∈ exterior S (x r) y := by
    have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r < t i :=
      eventually_all.mpr fun i => by
        filter_upwards [Ioo_mem_nhdsGT (ht i (Set.mem_univ _)).1] with r hr using hr.2
    filter_upwards [hall] with r hr
    intro i _
    exact ⟨by simpa [x, Finset.mem_compl.mp i.prop] using hr i, (ht i (Set.mem_univ _)).2⟩
  have hface {r} (hr : r ∈ Set.Ioo 0 L) (e : ↥S) :=
    hb e (x r) y (hv hr) (hx hr.1) r hr.1 hr.2.le (fun i h => by simp [x,h])
  have hmc : MeasurableSet (cube (↥(Sᶜ)) L) := measurableSet_region _ _
  refine (integrable_finsetSum Finset.univ (fun e _ => hbi e)).mono' ?_ ?_
  · let f (r : ℝ) := if r ∈ Set.Ioo 0 L then
        (exterior S (x r) y).indicator (slicedInner F S r) else 0
    have hf (r : ℝ) : Integrable (f r) := by
      unfold f
      split
      · rename_i hr
        apply (integrable_indicator_iff (hm r)).mpr
        exact integrable_finsetSum _ fun e _ =>
          (slicedFace_integral e F (hx hr.1) (hface hr e).1).1
      · exact integrable_zero _ _ _
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) (f := f)
      (fun r => (hf r).integrableOn.aestronglyMeasurable)
      ((ae_restrict_iff' hmc).mpr (.of_forall fun t ht => ?_))
    refine (hs t ht).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hL, he ht] with r hr htr
    simp only [f, ite_eq_left hr, Set.indicator_of_mem htr]
  · have hall : ∀ᵐ t ∂volume.restrict (cube _ L), ∀ e : ↥S,
        Integrable (fun u => B e (joinTimes e (t,u)))
          (volume.restrict (cube (↥(S.erase e.val)) 1)) :=
      ae_all_iff.mpr fun e => (hb' e).prod_right_ae
    filter_upwards [hall, ae_restrict_mem hmc] with t ht ht'
    apply le_of_tendsto (hs t ht').norm
    filter_upwards [Ioo_mem_nhdsGT hL, he ht'] with r hr htr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    unfold slicedFace
    simp only [ray_mask e F (hx hr.1)]
    refine norm_integral_le_of_norm_le (ht e)
      ((ae_restrict_iff' (measurableSet_region _ _)).mpr (.of_forall fun u hu =>
        (hface hr e).2 _ ?_))
    exact show (t,u) ∈ joinTimes e ⁻¹' ratios (x r) y e.val from by
      rw [joinTimes_preimage e (hx hr.1)]
      exact ⟨htr, hu⟩

section
open scoped Classical
variable {x y : Fin (m+1) → ℝ} {F : Fin (m+1) → ℝ → (Fin m → ℝ) → ℂ}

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

/-- **The limit zero at fixed values of the other variables.** Let `F` satisfy `MarkedBound` and be
continuous on the faces, and let the rescaled functions tend to zero at every point, for all faces
of the variables in `S`. Then the sum of the integrals over these faces, at fixed values `τ` of the
other variables, tends to zero. -/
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
  obtain ⟨C,hC⟩ := ray_power F hb hv e.val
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

end

end HTProof.BoxTrace
