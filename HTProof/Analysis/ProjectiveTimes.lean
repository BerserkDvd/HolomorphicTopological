module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini's theorem for integrals over positive times modulo scaling

Layer A of `SPEC.md`: no graph and no field appears here.

A function `F` of `N` positive times which is homogeneous of degree `-N` can be integrated over the
times modulo scaling. The space of times modulo scaling is represented by the faces of the cube
`(0, 1]^N` where one time is `1`: the integral of `F` is the sum over `e` of the integrals of `F`
over `t_e = 1`, `0 < t_i ≤ 1` for `i ≠ e`.

Here the last of `m + 2` times, called `v`, is integrated first, over the half-line, at fixed values
of the other times. The result is homogeneous of degree `-(m+1)` in the other times, and

  `∑_e ∫ F = ∑_e ∫ (∫_0^∞ F(t, v) dv)`   (`projective_fubini`),

with the faces for `m + 2` times on the left and for `m + 1` times on the right. The only hypothesis
on `F`, besides homogeneity, is that the integrals on the left converge absolutely. Then the double
integrals on the right converge absolutely (`projective_integrable`, `projective_inner`).

For the proof fix `t_e = 1` on the right. The part with `v ≤ 1` is an integral on the left. The part
with `v ≥ 1` becomes, after division of all times by `v`, the integral over the part of the face
`v = 1` where `t_e` is the largest of the other times. These parts cover this face, and they overlap
in null sets.
-/

@[expose] public section

namespace HTProof

open MeasureTheory Function Set

variable {m : ℕ}

section Sectors

/-- Division by the coordinate `e`, which is replaced by its inverse. -/
private noncomputable def invert (e : Fin (m+1)) (w : Fin (m+1) → ℝ) : Fin (m+1) → ℝ :=
  (w e)⁻¹ • update w e 1

private theorem invert_same (e : Fin (m+1)) (w : Fin (m+1) → ℝ) : invert e w e = (w e)⁻¹ := by
  simp [invert]

private theorem invert_ne {e j : Fin (m+1)} (h : j ≠ e) (w : Fin (m+1) → ℝ) :
    invert e w j = (w e)⁻¹ * w j := by
  simp [invert, h]

private theorem invert_invert (e : Fin (m+1)) {w : Fin (m+1) → ℝ} (h : w e ≠ 0) :
    invert e (invert e w) = w := by
  funext j
  rcases eq_or_ne j e with rfl | hj
  · simp [invert_same]
  · simp [invert_ne hj, invert_same, h]

/-- The derivative of `invert e` at `w`. -/
private noncomputable def invertD (e : Fin (m+1)) (w : Fin (m+1) → ℝ) :
    (Fin (m+1) → ℝ) →L[ℝ] (Fin (m+1) → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin'
    (((w e)⁻¹ • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)).updateCol e
      (-((w e)^2)⁻¹ • update w e 1)))

private theorem invertD_det (e : Fin (m+1)) (w : Fin (m+1) → ℝ) :
    (invertD e w).det = -((w e)^(m+2))⁻¹ := by
  rw [invertD, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', ← Matrix.cramer_apply,
    Matrix.cramer_smul, Matrix.cramer_one]
  simp [pow_add, mul_comm]

private theorem invert_deriv (e : Fin (m+1)) {w : Fin (m+1) → ℝ} (h : w e ≠ 0) :
    HasFDerivAt (invert e) (invertD e w) w := by
  refine hasFDerivAt_pi'' fun j => ?_
  have h1 : HasFDerivAt (fun x : Fin (m+1) → ℝ => (x e)⁻¹)
      (-((w e)^2)⁻¹ • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) e)) w :=
    (hasDerivAt_inv h).comp_hasFDerivAt w (hasFDerivAt_apply (𝕜 := ℝ) e w)
  rcases eq_or_ne j e with rfl | hj
  · simp only [invert_same]
    refine h1.congr_fderiv (ContinuousLinearMap.coe_injective
      (LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_))
    rcases eq_or_ne k j with rfl | hk
    · simp [invertD]
    · simp [invertD, hk, hk.symm]
  · simp only [invert_ne hj]
    refine (h1.mul (hasFDerivAt_apply (𝕜 := ℝ) j w)).congr_fderiv
      (ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_))
    rcases eq_or_ne k e with rfl | hk
    · simp [invertD, hj, mul_comm]
    · simp [invertD, Matrix.one_apply, Pi.single_apply, hk, hk.symm]

/-- The points of the cube whose coordinate `e` is the largest one. -/
private def sector (e : Fin (m+1)) : Set (Fin (m+1) → ℝ) :=
  {y | y ∈ Set.pi univ (fun _ => Ioc (0 : ℝ) 1) ∧ ∀ j, y j ≤ y e}

/-- The coordinate `e` lies in `T`, the others in `(0, 1]`. -/
private def slab (e : Fin (m+1)) (T : Set ℝ) : Set (Fin (m+1) → ℝ) :=
  Set.pi univ (update (fun _ => Ioc (0 : ℝ) 1) e T)

private theorem mem_slab {e : Fin (m+1)} {T : Set ℝ} {w : Fin (m+1) → ℝ} :
    w ∈ slab e T ↔ w e ∈ T ∧ ∀ j ≠ e, w j ∈ Ioc (0 : ℝ) 1 := by
  rw [slab, Set.mem_univ_pi]
  exact forall_update_iff (fun _ => Ioc (0 : ℝ) 1) fun j S => w j ∈ S

private theorem measurable_slab (e : Fin (m+1)) : MeasurableSet (slab e (Ici 1)) :=
  MeasurableSet.univ_pi fun j => by rcases eq_or_ne j e with rfl | hj <;> simp [*]

private theorem slab_pos {e : Fin (m+1)} {w : Fin (m+1) → ℝ} (hw : w ∈ slab e (Ici 1)) :
    0 < w e :=
  one_pos.trans_le (mem_slab.mp hw).1

private theorem invert_image (e : Fin (m+1)) : invert e '' slab e (Ici 1) = sector e := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h0 : 0 < (w e)⁻¹ := inv_pos.mpr (slab_pos hw)
    have h1 (j : Fin (m+1)) : invert e w j ∈ Ioc 0 (w e)⁻¹ := by
      rcases eq_or_ne j e with rfl | hj
      · rw [invert_same]
        exact ⟨h0, le_rfl⟩
      · have h2 := (mem_slab.mp hw).2 j hj
        rw [invert_ne hj]
        exact ⟨mul_pos h0 h2.1, mul_le_of_le_one_right h0.le h2.2⟩
    exact ⟨fun j _ => ⟨(h1 j).1, (h1 j).2.trans (inv_le_one_of_one_le₀ (mem_slab.mp hw).1)⟩,
      fun j => (h1 j).2.trans_eq (invert_same e w).symm⟩
  · rintro ⟨h1, h2⟩
    have h0 (j) : 0 < y j := (h1 j (mem_univ j)).1
    refine ⟨invert e y, mem_slab.mpr ⟨?_, fun j hj => ?_⟩, invert_invert e (h0 e).ne'⟩
    · rw [invert_same]
      exact (one_le_inv₀ (h0 e)).mpr (h1 e (mem_univ e)).2
    · rw [invert_ne hj, inv_mul_eq_div]
      exact ⟨div_pos (h0 j) (h0 e), (div_le_one (h0 e)).mpr (h2 j)⟩

private theorem invert_inj (e : Fin (m+1)) : InjOn (invert e) (slab e (Ici 1)) :=
  LeftInvOn.injOn (f₁' := invert e) fun _ hw => invert_invert e (slab_pos hw).ne'

private theorem deriv_slab (e : Fin (m+1)) (w) (hw : w ∈ slab e (Ici 1)) :
    HasFDerivWithinAt (invert e) (invertD e w) (slab e (Ici 1)) w :=
  (invert_deriv e (slab_pos hw).ne').hasFDerivWithinAt

/-- Two coordinates agree only in a null set. -/
private theorem diagonal_null {e j : Fin (m+1)} (h : e ≠ j) :
    volume {y : Fin (m+1) → ℝ | y e = y j} = 0 := by
  let K := LinearMap.ker ((LinearMap.proj e : (Fin (m+1) → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j)
  have hK : K ≠ ⊤ := fun ht => by
    have h1 : Pi.single e (1 : ℝ) ∈ K := ht ▸ Submodule.mem_top
    simp [K, h.symm] at h1
  refine measure_mono_null (fun y hy => ?_) (Measure.addHaar_submodule volume K hK)
  exact sub_eq_zero.mpr hy

/-- The cube is the union of the sectors, which overlap in null sets. -/
private theorem integral_sectors {g : (Fin (m+1) → ℝ) → ℂ}
    (hg : IntegrableOn g (Set.pi univ fun _ => Ioc (0 : ℝ) 1)) :
    ∫ y in Set.pi univ fun _ => Ioc (0 : ℝ) 1, g y = ∑ e, ∫ y in sector e, g y := by
  have hu : (Set.pi univ fun _ => Ioc (0 : ℝ) 1) = ⋃ e : Fin (m+1), sector e := by
    ext y
    simp only [mem_iUnion, sector, mem_ofPred_eq, exists_and_left, iff_self_and]
    exact fun _ => Finite.exists_max y
  have hm (e : Fin (m+1)) : MeasurableSet (sector e) := invert_image e ▸
    measurable_image_of_fderivWithin (measurable_slab e) (deriv_slab e) (invert_inj e)
  rw [hu] at hg ⊢
  rw [integral_iUnion_ae (fun e => (hm e).nullMeasurableSet) (fun e j hj => ?_) hg, tsum_fintype]
  exact measure_mono_null (fun y hy => le_antisymm (hy.2.2 e) (hy.1.2 j)) (diagonal_null hj)

/-- The coordinate `e` as the last one. -/
private theorem slab_prod (e : Fin (m+1)) (T : Set ℝ) (g : (Fin (m+1) → ℝ) → ℂ) :
    (IntegrableOn (fun p : (Fin m → ℝ) × ℝ => g (Fin.insertNth (α := fun _ => ℝ) e p.2 p.1))
      ((Set.pi univ fun _ => Ioc (0 : ℝ) 1) ×ˢ T) ↔ IntegrableOn g (slab e T)) ∧
    ∫ p in (Set.pi univ fun _ => Ioc (0 : ℝ) 1) ×ˢ T,
      g (Fin.insertNth (α := fun _ => ℝ) e p.2 p.1) = ∫ w in slab e T, g w := by
  let φ := MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) e).symm
  have hφ : MeasurePreserving φ (volume : Measure ((Fin m → ℝ) × ℝ)) volume :=
    ((volume_preserving_piFinSuccAbove (fun _ => ℝ) e).symm _).comp Measure.measurePreserving_swap
  have hs : φ ⁻¹' slab e T = (Set.pi univ fun _ => Ioc (0 : ℝ) 1) ×ˢ T := by
    ext ⟨x, v⟩
    change Fin.insertNth (α := fun _ => ℝ) e v x ∈ slab e T ↔ _
    rw [mem_slab, Fin.insertNth_apply_same, mem_prod, mem_univ_pi, and_comm]
    refine and_congr_left fun _ => ⟨fun h i => ?_, fun h j hj => ?_⟩
    · simpa using h _ (Fin.succAbove_ne e i)
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa using h i
  rw [← hs]
  exact ⟨hφ.integrableOn_comp_preimage φ.measurableEmbedding,
    hφ.setIntegral_preimage_emb φ.measurableEmbedding g _⟩

end Sectors

private theorem insert_last (e : Fin (m+1)) (a v : ℝ) (x : Fin m → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) e.castSucc a
      (Fin.insertNth (α := fun _ => ℝ) (Fin.last m) v x) =
    Fin.snoc (α := fun _ => ℝ) (Fin.insertNth (α := fun _ => ℝ) e a x) v := by
  rw [Fin.insertNth_last', Fin.insertNth_eq_iff]
  refine ⟨by simp, funext fun j => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [Fin.removeNth]

variable {F : (Fin (m+2) → ℝ) → ℂ}
  (hF : ∀ (c : ℝ) (t : Fin (m+2) → ℝ), 0 < c → (∀ i, 0 < t i) →
    F (c • t) = (c : ℂ) ^ (-(m+2) : ℤ) * F t)
  (hi : ∀ e : Fin (m+2), IntegrableOn (fun x : Fin (m+1) → ℝ =>
    F (Fin.insertNth (α := fun _ => ℝ) e 1 x)) (Set.pi univ fun _ => Ioc (0 : ℝ) 1))

include hF in
/-- The Jacobian of `invert e` cancels the factor from the homogeneity of `F`. -/
private theorem jacobian (e : Fin (m+1)) {w : Fin (m+1) → ℝ} (hw : w ∈ slab e (Ici 1)) :
    |(invertD e w).det| • F (Fin.insertNth (α := fun _ => ℝ) (Fin.last (m+1)) 1 (invert e w)) =
      F (Fin.snoc (α := fun _ => ℝ) (update w e 1) (w e)) := by
  have h0 := slab_pos hw
  have hs : Fin.insertNth (α := fun _ => ℝ) (Fin.last (m+1)) 1 (invert e w) =
      (w e)⁻¹ • Fin.snoc (α := fun _ => ℝ) (update w e 1) (w e) := by
    rw [Fin.insertNth_last']
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h0.ne']
    · simp only [Fin.snoc_castSucc, Pi.smul_apply, invert]
  rw [hs, hF _ _ (inv_pos.mpr h0) fun j => ?_, invertD_det, abs_neg, abs_of_pos (by positivity),
    Complex.real_smul, ← mul_assoc]
  · have h1 : (((w e)^(m+2))⁻¹ : ℝ) * ((w e)⁻¹ : ℝ) ^ (-(m+2) : ℤ) = 1 := by
      rw [zpow_neg, inv_zpow, inv_inv]
      exact inv_mul_cancel₀ (pow_ne_zero (m+2) h0.ne')
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_mul, h1, Complex.ofReal_one, one_mul]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Fin.snoc_last] using h0
    · rw [Fin.snoc_castSucc]
      rcases eq_or_ne j e with rfl | hj
      · simp
      · simpa [hj] using ((mem_slab.mp hw).2 j hj).1

include hF in
/-- **The integral over the last time is homogeneous** of degree `-(m+1)` in the other times. So the
theorems below can be applied again to the next time. -/
theorem projective_homogeneous (c : ℝ) (t : Fin (m+1) → ℝ) (hc : 0 < c) (ht : ∀ i, 0 < t i) :
    ∫ v in Ioi (0 : ℝ), F (Fin.snoc (α := fun _ => ℝ) (c • t) v) =
      (c : ℂ) ^ (-(m+1) : ℤ) * ∫ v in Ioi (0 : ℝ), F (Fin.snoc (α := fun _ => ℝ) t v) := by
  have h1 := integral_comp_mul_left_Ioi
    (fun v => F (Fin.snoc (α := fun _ => ℝ) (c • t) v)) 0 hc
  have h2 : ∀ v ∈ Ioi (0 : ℝ), F (Fin.snoc (α := fun _ => ℝ) (c • t) (c * v)) =
      (c : ℂ) ^ (-(m+2) : ℤ) * F (Fin.snoc (α := fun _ => ℝ) t v) := fun v hv => by
    rw [← hF c _ hc (Fin.lastCases (by simpa using hv) fun i => by simpa using ht i)]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  have h3 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul, mul_zero,
    Complex.real_smul, eq_comm, Complex.ofReal_inv, inv_mul_eq_iff_eq_mul₀ h3, ← mul_assoc,
    ← zpow_one_add₀ h3] at h1
  rw [h1, show (1 + -(m+2) : ℤ) = -(m+1) by ring]

include hF hi in
/-- The part with `v ≤ 1` is the integral over a face, the part with `v ≥ 1` over a sector. -/
private theorem face_split (e : Fin (m+1)) :
    IntegrableOn (fun p : (Fin m → ℝ) × ℝ =>
      F (Fin.snoc (α := fun _ => ℝ) (Fin.insertNth (α := fun _ => ℝ) e 1 p.1) p.2))
        ((Set.pi univ fun _ => Ioc (0 : ℝ) 1) ×ˢ Ioi 0) ∧
    ∫ p in (Set.pi univ fun _ => Ioc (0 : ℝ) 1) ×ˢ Ioi 0,
      F (Fin.snoc (α := fun _ => ℝ) (Fin.insertNth (α := fun _ => ℝ) e 1 p.1) p.2) =
    (∫ x in Set.pi univ fun _ => Ioc (0 : ℝ) 1,
      F (Fin.insertNth (α := fun _ => ℝ) e.castSucc 1 x)) +
    ∫ y in sector e, F (Fin.insertNth (α := fun _ => ℝ) (Fin.last (m+1)) 1 y) := by
  let g := fun y => F (Fin.insertNth (α := fun _ => ℝ) (Fin.last (m+1)) 1 y)
  have hc : slab (Fin.last m) (Ioc 0 1) = Set.pi univ fun _ => Ioc (0 : ℝ) 1 := by
    rw [slab, update_eq_self (Fin.last m) fun _ => Ioc (0 : ℝ) 1]
  have h1 := slab_prod (Fin.last m) (Ioc 0 1) fun y =>
    F (Fin.insertNth (α := fun _ => ℝ) e.castSucc 1 y)
  have h2 := slab_prod e (Ici 1) fun w => F (Fin.snoc (α := fun _ => ℝ) (update w e 1) (w e))
  simp only [insert_last, hc] at h1
  simp only [Fin.update_insertNth, Fin.insertNth_apply_same] at h2
  have h3 : IntegrableOn (fun w => F (Fin.snoc (α := fun _ => ℝ) (update w e 1) (w e)))
      (slab e (Ici 1)) := by
    refine IntegrableOn.congr_fun ?_ (fun w hw => jacobian hF e hw) (measurable_slab e)
    refine (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (measurable_slab e)
      (deriv_slab e) (invert_inj e) g).mp ?_
    exact invert_image e ▸ (hi (Fin.last (m+1))).mono_set fun y hy => hy.1
  have h4 : ∫ w in slab e (Ici 1), F (Fin.snoc (α := fun _ => ℝ) (update w e 1) (w e)) =
      ∫ y in sector e, g y := by
    rw [← invert_image, integral_image_eq_integral_abs_det_fderiv_smul volume (measurable_slab e)
      (deriv_slab e) (invert_inj e) g]
    exact (setIntegral_congr_fun (measurable_slab e) fun w hw => jacobian hF e hw).symm
  have h5 : ((Set.pi univ fun _ : Fin m => Ioc (0 : ℝ) 1) ×ˢ Ici (1 : ℝ) : Set _) =ᵐ[volume]
      ((Set.pi univ fun _ : Fin m => Ioc (0 : ℝ) 1) ×ˢ Ioi (1 : ℝ) : Set _) :=
    Measure.set_prod_ae_eq .rfl Ioi_ae_eq_Ici.symm
  have h6 := h1.1.mpr (hi e.castSucc)
  have h7 := h2.1.mpr h3
  rw [integrableOn_congr_set_ae h5] at h7
  rw [h4, setIntegral_congr_set h5] at h2
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), prod_union, setIntegral_union _ _ h6 h7, h1.2, h2.2]
  · exact ⟨h6.union h7, rfl⟩
  · exact Set.disjoint_prod.mpr (.inr (Ioc_disjoint_Ioi le_rfl))
  · exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod measurableSet_Ioi

include hF hi

/-- **Fubini for times modulo scaling, absolute convergence** of the double integral over the last
time `v` and the other times on the face `e`. -/
theorem projective_integrable (e : Fin (m+1)) :
    IntegrableOn (fun p : (Fin m → ℝ) × ℝ =>
      F (Fin.snoc (α := fun _ => ℝ) (Fin.insertNth (α := fun _ => ℝ) e 1 p.1) p.2))
        ((Set.pi univ fun _ => Ioc (0 : ℝ) 1) ×ˢ Ioi 0) :=
  (face_split hF hi e).1

/-- The integral over the last time converges absolutely for almost all values of the other times on
the face `e`, and it is an integrable function of them. -/
theorem projective_inner (e : Fin (m+1)) :
    (∀ᵐ x ∂volume.restrict (Set.pi univ fun _ : Fin m => Ioc (0 : ℝ) 1),
      IntegrableOn (fun v =>
        F (Fin.snoc (α := fun _ => ℝ) (Fin.insertNth (α := fun _ => ℝ) e 1 x) v)) (Ioi 0)) ∧
    IntegrableOn (fun x => ∫ v in Ioi (0 : ℝ),
      F (Fin.snoc (α := fun _ => ℝ) (Fin.insertNth (α := fun _ => ℝ) e 1 x) v))
        (Set.pi univ fun _ => Ioc (0 : ℝ) 1) := by
  have h := projective_integrable hF hi e
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  exact ⟨h.prod_right_ae, h.integral_prod_left⟩

/-- **Fubini for times modulo scaling.** Let `F` be homogeneous of degree `-(m+2)` in `m + 2`
positive times, and let its integrals over the faces of the cube where one time is `1` converge
absolutely. Their sum is the sum over the faces for the first `m + 1` times of the integrals of
`∫_0^∞ F(t, v) dv`. -/
theorem projective_fubini :
    ∑ e : Fin (m+2), ∫ x in Set.pi univ fun _ => Ioc (0 : ℝ) 1,
      F (Fin.insertNth (α := fun _ => ℝ) e 1 x) =
    ∑ e : Fin (m+1), ∫ x in Set.pi univ fun _ => Ioc (0 : ℝ) 1, ∫ v in Ioi (0 : ℝ),
      F (Fin.snoc (α := fun _ => ℝ) (Fin.insertNth (α := fun _ => ℝ) e 1 x) v) := by
  rw [Fin.sum_univ_castSucc, integral_sectors (hi (Fin.last (m+1))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← (face_split hF hi e).2]
  exact setIntegral_prod _ (face_split hF hi e).1

end HTProof
