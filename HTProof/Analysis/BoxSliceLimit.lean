module

public import HTProof.Analysis.BoxSlices

/-!
# Integrability of a limiting density on the whole exterior box

Layer A. Truncate the exterior box at the inner scale. A bound uniform
in the truncation and a pointwise limit on positive slices imply absolute
integrability of the limiting density up to the boundary.
-/

@[expose] public section

namespace HTProof.BoxTrace

open MeasureTheory Filter Topology

variable {m : ℕ} {S : Finset (Fin (m + 1))} {L : ℝ}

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

end HTProof.BoxTrace
