module

public import HTProof.Analysis.BoxRescale
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Taking the inner limit at fixed exterior variables

Layer A. Separate the unscaled variables from the unit box of ratios.
One integrable majorant on the product suffices to take the limit of
the sum of the inner integrals. No individual face limit is required.
-/

@[expose] public section

namespace HTProof.BoxTrace

open MeasureTheory Filter Topology

variable {m : ℕ} {S : Finset (Fin (m + 1))} (e : ↥S)
  {x y : Fin (m + 1) → ℝ} {L : ℝ}

def splitIndex (i : Fin m) : ↥(Sᶜ) ⊕ ↥(S.erase e.val) :=
  if h : e.val.succAbove i ∈ S then
    .inr ⟨_, Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, h⟩⟩
  else .inl ⟨_, Finset.mem_compl.mpr h⟩

theorem splitIndex_bijective : Function.Bijective (splitIndex e) := by
  constructor
  · intro i j h
    have hh := congrArg (Sum.elim (fun u : ↥(Sᶜ) => u.val) (fun u : ↥(S.erase e.val) => u.val)) h
    unfold splitIndex at hh
    split_ifs at hh <;> exact Fin.succAbove_right_injective hh
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · have h := Finset.mem_compl.mp hj
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (show j ≠ e.val from fun hz => h (hz.symm ▸ e.prop))
      exact ⟨i, by simp [splitIndex, h]⟩
    · obtain ⟨hne, h⟩ := Finset.mem_erase.mp hj
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨i, by simp [splitIndex, h]⟩

noncomputable def joinTimes :
    ((↥(Sᶜ) → ℝ) × (↥(S.erase e.val) → ℝ)) ≃ᵐ (Fin m → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : ↥(Sᶜ) ⊕ ↥(S.erase e.val) => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ)
      (Equiv.ofBijective (splitIndex e) (splitIndex_bijective e)).symm)

theorem joinTimes_apply (t : ↥(Sᶜ) → ℝ) (u : ↥(S.erase e.val) → ℝ) (i : Fin m) :
    joinTimes e (t, u) i = Sum.elim t u (splitIndex e i) := by
  let σ := Equiv.ofBijective (splitIndex e) (splitIndex_bijective e)
  have h := MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => ℝ)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ↥(Sᶜ) ⊕ ↥(S.erase e.val) => ℝ)).symm (t,u)) (σ i)
  rw [Equiv.symm_apply_apply] at h
  rw [joinTimes, MeasurableEquiv.trans_apply, h]
  change (MeasurableEquiv.sumPiEquivProdPi (fun _ : ↥(Sᶜ) ⊕ ↥(S.erase e.val) => ℝ)).symm (t,u) (σ i) = Sum.elim t u (σ i)
  cases σ i <;> rfl

theorem joinTimes_preserving : MeasurePreserving (joinTimes e) volume volume :=
  (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : ↥(Sᶜ) ⊕ ↥(S.erase e.val) => (volume : Measure ℝ))).trans
    (volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ)
      (Equiv.ofBijective (splitIndex e) (splitIndex_bijective e)).symm)

def exterior (S : Finset (Fin (m + 1))) (x y : Fin (m + 1) → ℝ) :=
  region (fun i : ↥(Sᶜ) => x i) (fun i => y i)

theorem joinTimes_preimage (hx : zeros x = S) :
    joinTimes e ⁻¹' ratios x y e.val =
      exterior S x y ×ˢ cube (↥(S.erase e.val)) 1 := by
  ext ⟨t,u⟩
  have hin (i) : x i = 0 ↔ i ∈ S := by rw [← hx, mem_zeros]
  simp only [Set.mem_preimage, Set.mem_prod, exterior, ratios, cube, region,
    Set.mem_pi, Set.mem_univ, true_implies, Function.comp_apply, Pi.zero_apply, joinTimes_apply]
  constructor
  · intro h
    constructor
    · rintro ⟨i, hi⟩
      have hne := Finset.mem_compl.mp hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (show i ≠ e.val from fun hz => hne (hz.symm ▸ e.prop))
      simpa [shrink, splitIndex, hne, mt (hin _).mp hne] using h j
    · rintro ⟨i, hi⟩
      obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      simpa [shrink, splitIndex, hi, (hin _).mpr hi] using h j
  · rintro ⟨ht, hu⟩ j
    by_cases hj : e.val.succAbove j ∈ S
    · simpa [shrink, splitIndex, hj, (hin _).mpr hj] using
        hu ⟨_, Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, hj⟩⟩
    · simpa [shrink, splitIndex, hj, mt (hin _).mp hj] using ht ⟨_, Finset.mem_compl.mpr hj⟩

variable (F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ)

noncomputable def mask (S : Finset (Fin (m + 1))) (i : Fin (m + 1)) : ℝ :=
  if i ∈ S then 0 else 1

theorem ray_mask (hx : zeros x = S) (r : ℝ) :
    ray F (mask S) e.val r = ray F x e.val r := by
  have hf : factor (mask S ∘ e.val.succAbove) r = factor (x ∘ e.val.succAbove) r := by
    funext i
    by_cases hi : x (e.val.succAbove i) = 0 <;> simp [factor, mask, ← hx, hi]
  funext u
  have hh : rescale (mask S ∘ e.val.succAbove) r u = rescale (x ∘ e.val.succAbove) r u := by
    funext i
    rw [rescale, rescale, hf]
  rw [ray, ray, hh, hf]

/-- At fixed exterior times the only integration is over inner time ratios.
The definition is independent of the exterior box. -/
noncomputable def slicedFace (r : ℝ) (t : ↥(Sᶜ) → ℝ) : ℂ :=
  ∫ u in cube (↥(S.erase e.val)) 1, ray F (mask S) e.val r (joinTimes e (t, u))

noncomputable def slicedInner (S : Finset (Fin (m + 1)))
    (r : ℝ) (t : ↥(Sᶜ) → ℝ) : ℂ :=
  ∑ e : ↥S, slicedFace e F r t

theorem join_integrable {A : Type} [NormedAddCommGroup A] (hx : zeros x = S)
    {f : (Fin m → ℝ) → A} (hf : IntegrableOn f (ratios x y e.val)) :
    Integrable (f ∘ joinTimes e)
      ((volume.restrict (exterior S x y)).prod (volume.restrict (cube (↥(S.erase e.val)) 1))) := by
  have hi := ((joinTimes_preserving e).integrableOn_comp_preimage
    (joinTimes e).measurableEmbedding).mpr hf
  rw [joinTimes_preimage e hx] at hi
  rw [Measure.prod_restrict]
  exact hi

theorem slicedFace_integral (hx : zeros x = S) {r : ℝ}
    (hi : IntegrableOn (ray F x e.val r) (ratios x y e.val)) :
    IntegrableOn (slicedFace e F r) (exterior S x y) ∧
    (∫ t in exterior S x y, slicedFace e F r t) =
      ∫ u in ratios x y e.val, ray F x e.val r u := by
  have h := join_integrable e hx hi
  have he := (joinTimes_preserving e).setIntegral_preimage_emb
    (joinTimes e).measurableEmbedding (ray F x e.val r) (ratios x y e.val)
  rw [joinTimes_preimage e hx] at he
  have hprod := integral_prod _ h
  rw [Measure.prod_restrict] at hprod
  unfold slicedFace
  simp only [ray_mask e F hx]
  exact ⟨h.integral_prod_left, hprod.symm.trans he⟩

theorem slicedFace_bound (hx : zeros x = S) {B : (Fin m → ℝ) → ℝ}
    (hi : IntegrableOn B (ratios x y e.val)) {r : ℝ}
    (hb : ∀ u ∈ ratios x y e.val, ‖ray F x e.val r u‖ ≤ B u) :
    ∀ᵐ t ∂volume.restrict (exterior S x y), ‖slicedFace e F r t‖ ≤
      ∫ u in cube (↥(S.erase e.val)) 1, B (joinTimes e (t, u)) := by
  have hm : MeasurableSet (exterior S x y) := measurableSet_region _ _
  filter_upwards [(join_integrable e hx hi).prod_right_ae, ae_restrict_mem hm] with t ht ht'
  simp only [slicedFace, ray_mask e F hx]
  refine norm_integral_le_of_norm_le ht ((ae_restrict_iff' (measurableSet_region _ _)).mpr
    (.of_forall fun u hu => hb _ ?_))
  exact show (t,u) ∈ joinTimes e ⁻¹' ratios x y e.val from by
    rw [joinTimes_preimage e hx]
    exact ⟨ht', hu⟩

theorem tendsto_inner_of_slices (hL : 0 < L) (hx : zeros x = S)
    (hdom : ∀ e : ↥S, ∃ B : (Fin m → ℝ) → ℝ, IntegrableOn B (ratios x y e.val) ∧
      ∀ r : ℝ, 0 < r → r ≤ L → IntegrableOn (ray F x e.val r) (ratios x y e.val) ∧
        ∀ u ∈ ratios x y e.val, ‖ray F x e.val r u‖ ≤ B u)
    (d : Density S) (hs : ∀ t ∈ exterior S x y,
      Tendsto (fun r => slicedInner F S r t) (𝓝[>] 0) (𝓝 (d t))) :
    Tendsto (inner F x y) (𝓝[>] 0) (𝓝 (mass S d x y)) := by
  choose B hi hb using hdom
  let b := fun (e : ↥S) (t : ↥(Sᶜ) → ℝ) =>
    ∫ u in cube (↥(S.erase e.val)) 1, B e (joinTimes e (t,u))
  have hbi (e : ↥S) : IntegrableOn (b e) (exterior S x y) :=
    (join_integrable e hx (hi e)).integral_prod_left
  have hf {r} (hr : r ∈ Set.Ioc (0 : ℝ) L) (e : ↥S) :=
    slicedFace_integral e F hx (hb e r hr.1 hr.2).1
  rw [mass, ite_eq_left (show S ⊆ zeros x by rw [hx])]
  refine Tendsto.congr' (f₁ := fun r => ∫ t in exterior S x y, slicedInner F S r t) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT hL] with r hr
    rw [inner_eq _ _ _ hr.1, hx, ← Finset.sum_attach]
    simp only [slicedInner, Finset.attach_eq_univ]
    rw [integral_finsetSum _ (fun e _ => (hf hr e).1)]
    exact Finset.sum_congr rfl fun e _ => (hf hr e).2
  · refine tendsto_integral_filter_of_dominated_convergence (fun t => ∑ e : ↥S, b e t)
      ?_ ?_ (integrable_finsetSum _ (fun e _ => hbi e))
      ((ae_restrict_iff' (measurableSet_region _ _)).mpr (.of_forall hs))
    · filter_upwards [Ioc_mem_nhdsGT hL] with r hr
      exact (integrable_finsetSum _ (fun e _ => (hf hr e).1)).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT hL] with r hr
      have hall : ∀ᵐ t ∂volume.restrict (exterior S x y),
          ∀ e : ↥S, ‖slicedFace e F r t‖ ≤ b e t :=
        ae_all_iff.mpr fun e => slicedFace_bound e F hx (hi e) (hb e r hr.1 hr.2).2
      filter_upwards [hall] with t ht
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ht e)

end HTProof.BoxTrace
