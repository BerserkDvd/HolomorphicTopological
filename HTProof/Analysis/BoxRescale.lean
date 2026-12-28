module

public import HTProof.Analysis.BoxResidue
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Pulling back the shrinking sides of a box

Layer A. The coordinates with lower endpoint zero are rescaled. Each other
coordinate is left unchanged. This works also for an empty set of variables.
-/

@[expose] public section

namespace HTProof.BoxTrace

open MeasureTheory Filter Topology

variable {ι : Type*} {a b : ι → ℝ} {L r : ℝ}

noncomputable def factor (a : ι → ℝ) (r : ℝ) (i : ι) : ℝ := if a i = 0 then r else 1

noncomputable def rescale (a : ι → ℝ) (r : ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun i => factor a r i * u i

theorem continuous_rescale [Fintype ι] (a : ι → ℝ) (r : ℝ) :
    Continuous (rescale a r) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

theorem factor_pos (a : ι → ℝ) (hr : 0 < r) (i : ι) : 0 < factor a r i := by
  unfold factor
  split <;> positivity

theorem rescale_iff (hr : 0 < r) (u : ι → ℝ) :
    rescale a r u ∈ region a (shrink a b r) ↔ u ∈ region a (shrink a b 1) := by
  have h (i : ι) : rescale a r u i ∈ Set.Ioc (a i) (shrink a b r i) ↔
      u i ∈ Set.Ioc (a i) (shrink a b 1 i) := by
    by_cases hi : a i = 0
    · simpa only [rescale, factor, shrink, hi, ↓reduceIte, Set.mem_Ioc,
        mul_pos_iff_of_pos_left hr] using and_congr_right (a := 0 < u i)
          (fun _ => show r * u i ≤ r ↔ u i ≤ 1 from by
            simpa using (mul_le_mul_iff_right₀ hr : r * u i ≤ r * 1 ↔ u i ≤ 1))
    · simp [rescale, factor, shrink, hi]
  exact ⟨fun ht i hi => (h i).mp (ht i hi), fun ht i hi => (h i).mpr (ht i hi)⟩

theorem integral_rescale [Fintype ι] (a b : ι → ℝ) (hr : 0 < r) (f : (ι → ℝ) → ℂ) :
    ∫ t in region a (shrink a b r), f t =
      ∫ u in region a (shrink a b 1), (∏ i, factor a r i) • f (rescale a r u) := by
  classical
  let D : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    (Matrix.toLin' (Matrix.diagonal (factor a r))).toContinuousLinearMap
  have hD (u : ι → ℝ) : D u = rescale a r u := by
    funext i
    exact Matrix.mulVec_diagonal _ _ _
  have hd : |D.det| = ∏ i, factor a r i := by
    change |LinearMap.det (Matrix.toLin' (Matrix.diagonal (factor a r)))| = _
    rw [LinearMap.det_toLin', Matrix.det_diagonal, abs_of_pos
      (Finset.prod_pos fun i _ => factor_pos a hr i)]
  have hs : D '' (region a (shrink a b 1)) = region a (shrink a b r) := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hD]
      exact (rescale_iff hr _).mpr hu
    · intro ht
      let u := fun i => t i / factor a r i
      have he : rescale a r u = t := funext fun i => mul_div_cancel₀ _ (factor_pos a hr i).ne'
      exact ⟨u, (rescale_iff hr u).mp (he.symm ▸ ht), (hD _).trans he⟩
  have hi : Function.Injective D := by
    intro u v h
    rw [hD, hD] at h
    exact funext fun i => mul_left_cancel₀ (factor_pos a hr i).ne' (congrFun h i)
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_region a (shrink a b 1)) (f := D) (f' := fun _ => D)
    (fun _ _ => D.hasFDerivAt.hasFDerivWithinAt) hi.injOn f
  rw [hs] at h
  simpa only [hD, hd] using h

variable {m : ℕ}

/-- Fixed domain, including normalized inner times and unscaled exterior times. -/
noncomputable def ratios (x y : Fin (m + 1) → ℝ) (e : Fin (m + 1)) : Set (Fin m → ℝ) :=
  region (x ∘ e.succAbove) (shrink (x ∘ e.succAbove) (y ∘ e.succAbove) 1)

noncomputable def ray (F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ)
    (x : Fin (m + 1) → ℝ) (e : Fin (m + 1)) (r : ℝ) (u : Fin m → ℝ) : ℂ :=
  (∏ i, factor (x ∘ e.succAbove) r i) • F e r (rescale (x ∘ e.succAbove) r u)

theorem inner_eq (F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ)
    (x y : Fin (m + 1) → ℝ) (hr : 0 < r) :
    inner F x y r = ∑ e ∈ zeros x, ∫ u in ratios x y e, ray F x e r u := by
  exact Finset.sum_congr rfl fun e _ =>
    integral_rescale (x ∘ e.succAbove) (y ∘ e.succAbove) hr (F e r)

theorem Valid.exists_floor {x y : Fin (m + 1) → ℝ} (hv : Valid L x y) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ i, x i ≠ 0 → η ≤ x i := by
  have h : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ i, x i ≠ 0 → z ≤ x i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : x i = 0
    · simp [hi]
    filter_upwards [Ioc_mem_nhdsGT ((hv i).1.lt_of_ne (Ne.symm hi))] with z hz
    exact fun _ => hz.2
  obtain ⟨η, hη, hη'⟩ := ((show ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Set.Ioc (0 : ℝ) 1 from
    Ioc_mem_nhdsGT one_pos).and h).exists
  exact ⟨η, hη.1, hη.2, hη'⟩

/-- Sort the times, breaking ties so the marked entry is the last inner one.
The next entry is bounded below independently of the scale. -/
theorem sort_ray {x y : Fin (m + 1) → ℝ} {e : Fin (m + 1)} (he : e ∈ zeros x)
    (hproper : zeros x ≠ Finset.univ) {η : ℝ} (hη : ∀ i, x i ≠ 0 → η ≤ x i)
    (hr : 0 < r) (hrη : r < η) {u : Fin m → ℝ} (hu : u ∈ ratios x y e) :
    let t := Fin.insertNth (α := fun _ => ℝ) e r (rescale (x ∘ e.succAbove) r u)
    ∃ (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)), Monotone (t ∘ σ) ∧
      j.val = (σ.symm e).val + 1 ∧ η ≤ t (σ j) ∧ ∀ i, σ i ∈ zeros x ↔ i.val < j.val := by
  intro t
  have ht : t e = r := by simp [t]
  have hb : ∀ i, (i ∈ zeros x → t i ≤ r) ∧ (i ∉ zeros x → η < t i) := by
    rw [Fin.forall_iff_succAbove e]
    refine ⟨by simp [he, ht], fun i => ?_⟩
    have hi := hu i (Set.mem_univ _)
    simp only [t, Fin.insertNth_apply_succAbove, mem_zeros, rescale, factor,
      Function.comp_apply, shrink, Set.mem_Ioc] at hi ⊢
    constructor
    · intro h
      simp only [h, ↓reduceIte] at hi ⊢
      exact mul_le_of_le_one_right hr.le hi.2
    · intro h
      rw [ite_eq_right h, one_mul]
      exact (hη _ h).trans_lt hi.1
  let w := fun i => if i = e then η else t i
  have hw : w e = η := ite_eq_left rfl
  have hi (i) (h : i ∈ zeros x) (hne : i ≠ e) : w i < η := by
    rw [show w i = t i from ite_eq_right hne]
    exact ((hb i).1 h).trans_lt hrη
  have ho (i) (h : i ∉ zeros x) : η < w i := by
    rw [show w i = t i from ite_eq_right (show i ≠ e from fun h' => h (h'.symm ▸ he))]
    exact (hb i).2 h
  let σ := Tuple.sort w
  have hm : Monotone (w ∘ σ) := Tuple.monotone_sort w
  have hpre (i) : σ i ∈ zeros x ↔ i ≤ σ.symm e := by
    by_cases h : σ i = e
    · have h' := σ.injective (h.trans (σ.apply_symm_apply _).symm)
      simp [h', he]
    constructor
    · intro hmem
      by_contra! hlt
      have hle : w (σ (σ.symm e)) ≤ w (σ i) := hm hlt.le
      rw [σ.apply_symm_apply, hw] at hle
      exact (hi _ hmem h).not_ge hle
    · intro hle
      by_contra hmem
      have h' : w (σ i) ≤ w (σ (σ.symm e)) := hm hle
      rw [σ.apply_symm_apply, hw] at h'
      exact (ho _ hmem).not_ge h'
  have hj : (σ.symm e).val + 1 < m + 1 := by
    by_contra! h
    exact hproper (Finset.eq_univ_of_forall fun i => by
      have h' := (hpre (σ.symm i)).mpr (by omega)
      rwa [σ.apply_symm_apply] at h')
  let j : Fin (m + 1) := ⟨_, hj⟩
  have hpos : j.val = (σ.symm e).val + 1 := rfl
  refine ⟨σ, j, ?_, hpos, ((hb _).2 (mt (hpre j).mp (by omega))).le, fun i => ?_⟩
  · intro i k hik
    change t (σ i) ≤ t (σ k)
    have h : w (σ i) ≤ w (σ k) := hm hik
    by_cases hk : σ k = e
    · rw [hk, ht]
      exact (hb _).1 ((hpre i).mpr (hik.trans_eq
        (σ.injective (hk.trans (σ.apply_symm_apply e).symm))))
    rw [show w (σ k) = t (σ k) from ite_eq_right hk] at h
    by_cases hi' : σ i = e
    · rw [hi', hw] at h
      rw [hi', ht]
      exact hrη.le.trans h
    simpa only [w, ite_eq_right hi'] using h
  · rw [hpre]
    omega

end HTProof.BoxTrace
