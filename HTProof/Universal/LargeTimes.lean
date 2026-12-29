module

public import HTProof.Analysis.BoxMajorant
public import HTProof.Universal.DefectLimits
public import HTProof.Universal.PropagatorRadial
public import HTProof.Universal.SingleVertex

/-!
# The faces of a time integral at large scales

Layer U, for D1 in section 7 of `SPEC.md`. The times `t_j > 0` of the edges of a graph are compared
with the times

  `u_j = t_j / (1 + t_j)`   (`heatTimes`),

which are less than one. With `κ_j = u_j / t_j = 1 / (1 + t_j)` (`heatRatio`), the integral over the
positions at the times `t` is that at the times `u`, for the test form multiplied by
`exp (∑_j |x_j|²)` with the position differences `x_j` (`Graph.heatTest`), times the number

  `∏_j κ_j^(H_j) (√κ_j)^(T_j) · ∏_i κ_(q i) · ∏_(j ∈ K) κ_j`   (`heatFactor`).

Here `H_j` and `T_j` are the numbers of complex and of real dimensions of the edge `j`, the word `q`
lists the edges of the holomorphic derivatives, and `K` is the set of the time differentials. The
identity is proved in `HeatRescale.lean`. This file contains the estimate for which it is used.

Consider the face of the cube `(0, L]^(m+1)` on which the time of the edge `e` is `L`, and let `K`
be the set of the other edges. Let `f` satisfy `‖f u‖ ∏_j u_j ≤ C √u_i` for every `i`, as the
integrals over the positions do (`Graph.Defect.Majorized`), and let `H_j + T_j > 0` for all `j`.
Then the integral over the face of the factor times `f (u)` tends to zero for `L → ∞`
(`tendsto_face_large`, `Graph.Defect.Majorized.tendsto_face_large`).

For the proof let `a = 1 / (2 (m+1))`. The geometric mean of the bounds of `f` is
`‖f u‖ ≤ C ∏_j u_j^(a-1)`, and the factor is at most `√κ_e ∏_(j ≠ e) κ_j^(3/2)`. For `L ≥ 1` the
integrand is therefore at most `2 C √κ_e` times the product over `j ≠ e` of the functions
`t_j^(a-1) (1 + t_j)^(-a-1/2)`, which are integrable on the half-line (`integrableOn_tail`). So the
integral is at most a constant times `(1 + L)^(-1/2)` (`exists_norm_integral_face_le`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory Filter Topology

variable {m k : ℕ}

section Times

/-- The times `t / (1 + t)`. -/
def heatTimes (t : Fin m → ℝ) : Fin m → ℝ := fun e => t e / (1 + t e)

/-- The ratios `1 / (1 + t)` of the times `t / (1 + t)` and `t`. -/
def heatRatio (t : Fin m → ℝ) : Fin m → ℝ := fun e => (1 + t e)⁻¹

/-- The factor of an integrand when the time of each edge `e` is multiplied by `κ e`. The edge has
`H e` complex and `T e` real dimensions, the word `q` lists the edges of the holomorphic derivatives
and `K` is the set of the time differentials. -/
def heatFactor (H T : Fin m → ℕ) (q : Fin k → Fin m) (K : Finset (Fin m)) (κ : Fin m → ℝ) : ℝ :=
  (∏ e, κ e ^ H e * √(κ e) ^ T e) * (∏ i, κ (q i)) * ∏ e ∈ K, κ e

variable {t : Fin m → ℝ}

theorem heatTimes_pos (ht : ∀ e, 0 < t e) (e : Fin m) : 0 < heatTimes t e :=
  div_pos (ht e) (by linarith [ht e])

theorem heatTimes_lt_one (ht : ∀ e, 0 < t e) (e : Fin m) : heatTimes t e < 1 :=
  (div_lt_one (by linarith [ht e])).mpr (by linarith)

theorem heatTimes_mem (ht : ∀ e, 0 < t e) : heatTimes t ∈ timeCube m :=
  fun e _ => ⟨heatTimes_pos ht e, (heatTimes_lt_one ht e).le⟩

theorem heatTimes_mono (ht : ∀ e, 0 < t e) {i e : Fin m} (h : t i ≤ t e) :
    heatTimes t i ≤ heatTimes t e := by
  have hi := ht i
  have he := ht e
  rw [heatTimes, heatTimes, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem heatRatio_pos (ht : ∀ e, 0 < t e) (e : Fin m) : 0 < heatRatio t e :=
  inv_pos.mpr (by linarith [ht e])

theorem heatRatio_le_one (ht : ∀ e, 0 < t e) (e : Fin m) : heatRatio t e ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [ht e])

/-- The factor by which the times are multiplied. -/
theorem heatTimes_div (ht : ∀ e, 0 < t e) : (fun e => heatTimes t e / t e) = heatRatio t :=
  funext fun e => by rw [heatTimes, heatRatio, div_right_comm, div_self (ht e).ne', one_div]

/-- The inverse times differ by one. So the exponents `|x|² / t` of the Gaussians at the times `t`
and `t / (1 + t)` differ by `|x|²`, which does not depend on the time. -/
theorem heatTimes_inv_sub (ht : ∀ e, 0 < t e) :
    (fun e => (heatTimes t e)⁻¹ - (t e)⁻¹) = fun _ => 1 :=
  funext fun e => by
    rw [heatTimes, inv_div, add_div, div_self (ht e).ne', one_div, add_sub_cancel_left]

/-- If every edge has a positive dimension and `κ ≤ 1`, the factor is at most
`∏_e √κ_e ∏_(e ∈ K) κ_e`. -/
theorem heatFactor_bounds {H T : Fin m → ℕ} (hd : ∀ e, 0 < H e + T e) (q : Fin k → Fin m)
    (K : Finset (Fin m)) {κ : Fin m → ℝ} (h0 : ∀ e, 0 ≤ κ e) (h1 : ∀ e, κ e ≤ 1) :
    0 ≤ heatFactor H T q K κ ∧
      heatFactor H T q K κ ≤ (∏ e, √(κ e)) * ∏ e ∈ K, κ e := by
  have hs (e : Fin m) : 0 ≤ √(κ e) := Real.sqrt_nonneg _
  have hK : 0 ≤ ∏ e ∈ K, κ e := Finset.prod_nonneg fun e _ => h0 e
  have hE (e : Fin m) : 0 ≤ κ e ^ H e * √(κ e) ^ T e :=
    mul_nonneg (pow_nonneg (h0 e) _) (pow_nonneg (hs e) _)
  have hq : 0 ≤ ∏ i, κ (q i) := Finset.prod_nonneg fun i _ => h0 _
  refine ⟨mul_nonneg (mul_nonneg (Finset.prod_nonneg fun e _ => hE e) hq) hK,
    mul_le_mul_of_nonneg_right ?_ hK⟩
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun e _ => hE e)
    (Finset.prod_le_one₀ (fun i _ => h0 _) fun i _ => h1 _)).trans
      (Finset.prod_le_prod₀ (fun e _ => hE e) fun e _ => ?_)
  have hp : κ e ^ H e * √(κ e) ^ T e = √(κ e) ^ (2 * H e + T e) := by
    rw [pow_add, pow_mul, Real.sq_sqrt (h0 e)]
  rw [hp]
  exact pow_le_of_le_one (hs e) (Real.sqrt_le_one.mpr (h1 e)) (by have := hd e; omega)

end Times

section Test

variable {n H T : ℕ}

/-- The test form times the inverse `exp (∑_e c_e |x_e|²)` of a Gaussian in the differences `x_e` of
the positions along the edges, for constants `c_e`. -/
def Graph.heatTest (G : Graph (n+1) m) (c : Fin m → ℝ) (a : TestForm n H T) : TestForm n H T :=
  fun x => (Real.exp (∑ e, c e * Space.esq (G.anchoredDiff x e)) : ℂ) • a x

/-- If the test form has compact support in the positions of all vertices, this is test data. -/
theorem IsTestData.heatTest {a : TestForm n H T} (ha : IsTestData a)
    (hc : ∃ R : ℝ, ∀ x, (∃ v, R < ‖x v‖) → a x = 0) (G : Graph (n+1) m) (c : Fin m → ℝ) :
    IsTestData (G.heatTest c a) := by
  obtain ⟨hs, -, v₀, K, hK, hv⟩ := ha
  obtain ⟨R, hR⟩ := hc
  have hq (e : Fin m) : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin n → Space H T =>
      Space.esq (G.anchoredDiff x e) :=
    Space.esq_smooth.comp (contDiff_pi.mp (G.anchoredDiff (H := H) (T := T)).contDiff e)
  have hf (I) : ContDiff ℝ (⊤ : ℕ∞) (Form.coeff I (G.heatTest c a)) := by
    have h1 : Form.coeff I (G.heatTest c a) = fun x =>
        (Real.exp (∑ e, c e * Space.esq (G.anchoredDiff x e)) : ℂ) * Form.coeff I a x :=
      funext fun x => map_smul (Grassmann.coeff I) _ (a x)
    rw [h1]
    exact (Complex.ofRealCLM.contDiff.comp
      (ContDiff.exp (ContDiff.sum fun e _ => contDiff_const.mul (hq e)))).mul (hs I)
  have hz (I) : HasCompactSupport (Form.coeff I (G.heatTest c a)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Fin n → Space H T) (max R 0)) fun x hx => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
    by_contra h
    push Not at h
    obtain ⟨v, hv⟩ := h
    exact hx (by simp [Form.coeff, Graph.heatTest, hR x ⟨v, (le_max_left R 0).trans_lt hv⟩])
  refine ⟨hf, fun I k => ?_, v₀, K, hK, fun x hx => by simp [Graph.heatTest, hv x hx]⟩
  exact ((hf I).continuous_iteratedFDeriv
    (by exact_mod_cast le_top)).bounded_above_of_compact_support ((hz I).iteratedFDeriv k)

end Test

section Estimate

/-- A product over the edges other than `e`. -/
theorem prod_erase_succAbove (e : Fin (m+1)) (f : Fin (m+1) → ℝ) :
    ∏ j ∈ Finset.univ.erase e, f j = ∏ j : Fin m, f (e.succAbove j) := by
  rw [Fin.univ_succAbove m e, Finset.erase_cons, Finset.prod_map]
  rfl

/-- The function `t^(a-1) (1+t)^(-a-1/2)` is integrable on the half-line for `a > 0`. -/
theorem integrableOn_tail {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (a-1) * (1+t) ^ (-(a + 1/2))) (Set.Ioi 0) volume := by
  have hm : Measurable fun t : ℝ => t ^ (a-1) * (1+t) ^ (-(a + 1/2)) := by fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun t : ℝ => t ^ (a-1)) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine h1.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  · refine (integrableOn_Ioi_rpow_of_lt (show (-(3/2) : ℝ) < -1 by norm_num) one_pos).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := one_pos.trans ht
    rw [Real.norm_of_nonneg (by positivity),
      show (-(3/2) : ℝ) = (a-1) + (-(a + 1/2)) by ring, Real.rpow_add ht0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith))
      (by positivity)

/-- The product of these functions of independent variables is integrable. -/
theorem integrableOn_prod_tail (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : Fin m → ℝ => ∏ j, (x j ^ (a-1) * (1 + x j) ^ (-(a + 1/2))))
      (Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ)) volume := by
  have h := Integrable.fintype_prod (ι := Fin m)
    (f := fun _ (t : ℝ) => t ^ (a-1) * (1+t) ^ (-(a + 1/2)))
    (μ := fun _ => (volume : Measure ℝ).restrict (Set.Ioi 0)) fun _ => integrableOn_tail ha
  rwa [← Measure.restrict_pi_pi] at h

private theorem tail_eq {a t : ℝ} (ht : 0 < t) :
    √((1+t)⁻¹) * (1+t)⁻¹ * (t / (1+t)) ^ (a-1) = t ^ (a-1) * (1+t) ^ (-(a + 1/2)) := by
  have h1 : (0 : ℝ) < 1+t := by linarith
  rw [Real.sqrt_eq_rpow, Real.inv_rpow h1.le, ← Real.rpow_neg h1.le, ← Real.rpow_neg_one,
    ← Real.rpow_add h1, Real.div_rpow ht.le h1.le, div_eq_mul_inv (t ^ _), ← Real.rpow_neg h1.le,
    mul_left_comm, ← Real.rpow_add h1]
  congr 2
  ring

private theorem last_le {a L : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hL : 1 ≤ L) :
    √((1+L)⁻¹) * (L / (1+L)) ^ (a-1) ≤ 2 * √((1+L)⁻¹) := by
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h1 : (1/2 : ℝ) ≤ L / (1+L) := by
    rw [div_le_div_iff₀ two_pos (by linarith)]
    linarith
  calc (L / (1+L)) ^ (a-1) ≤ (1/2 : ℝ) ^ (a-1) :=
        Real.rpow_le_rpow_of_nonpos one_half_pos h1 (by linarith)
    _ = 2 ^ (1-a) := by
        rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_sub]
    _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = 2 := Real.rpow_one 2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The estimate on a face.** For `L ≥ 1` let `F` be a function of the times `x_j ≤ L` of the
edges other than `e`. Let `T` be the times of all edges, with `T_e = L`, and let `u = T / (1 + T)`
and `κ = 1 / (1 + T)`. If `‖F x‖ ∏_j u_j ≤ C ∏_j √κ_j ∏_(j ≠ e) κ_j √u_i` for every `i`, the
integral of `F` is at most a constant times `(1 + L)^(-1/2)`. The constant depends only on `C`
and `m`. -/
theorem exists_norm_integral_face_le (e : Fin (m+1)) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ, ∀ (L : ℝ) (F : (Fin m → ℝ) → V), 1 ≤ L →
      (∀ x ∈ Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) L, ∀ i,
        let T := Fin.insertNth (α := fun _ => ℝ) e L x
        ‖F x‖ * ∏ j, heatTimes T j ≤ C * ((∏ j, √(heatRatio T j)) *
          ∏ j ∈ Finset.univ.erase e, heatRatio T j) * √(heatTimes T i)) →
      ‖∫ x in Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) L, F x‖ ≤ B * √((1+L)⁻¹) := by
  let a : ℝ := 1 / (2 * ((m : ℝ) + 1))
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    refine (div_le_one (by positivity)).mpr ?_
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  let g : (Fin m → ℝ) → ℝ := fun x => ∏ j, (x j ^ (a-1) * (1 + x j) ^ (-(a + 1/2)))
  have hg : IntegrableOn g (Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ)) volume :=
    integrableOn_prod_tail m ha
  refine ⟨C * 2 * ∫ x in Set.pi Set.univ fun _ : Fin m => Set.Ioi (0 : ℝ), g x,
    fun L F hL hF => ?_⟩
  have hm : MeasurableSet (Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) L) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hm' : MeasurableSet (Set.pi Set.univ fun _ : Fin m => Set.Ioi (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hsub : (Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) L) ⊆
      Set.pi Set.univ fun _ => Set.Ioi 0 := fun x hx j hj => (hx j hj).1
  have hbound : ∀ x ∈ Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) L,
      ‖F x‖ ≤ C * (2 * √((1+L)⁻¹)) * g x := by
    intro x hx
    have hx0 : ∀ j, 0 < x j := fun j => (hx j (Set.mem_univ j)).1
    have hT := insertNth_pos e (one_pos.trans_le hL) hx0
    have h1 := le_prod_rpow_of_forall_le_sqrt (norm_nonneg (F x))
      (mul_nonneg hC (mul_nonneg (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _)
        (Finset.prod_nonneg fun j _ => (heatRatio_pos hT j).le))) _ (heatTimes_pos hT) (hF x hx)
    have hg' : g x = ∏ j, (√((1 + x j)⁻¹) * (1 + x j)⁻¹ * (x j / (1 + x j)) ^ (a-1)) :=
      Finset.prod_congr rfl fun j _ => (tail_eq (hx0 j)).symm
    refine h1.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (last_le ha ha1 hL) hC)
      (Finset.prod_nonneg fun j _ => by have := hx0 j; positivity)))
    rw [hg', prod_erase_succAbove, Fin.prod_univ_succAbove _ e, Fin.prod_univ_succAbove _ e,
      show (-1 + 1 / (2 * ((m : ℝ) + 1))) = a - 1 by ring]
    simp only [heatTimes, heatRatio, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      Finset.prod_mul_distrib]
    ring
  refine (norm_integral_le_of_norm_le ((hg.mono_set hsub).const_mul _)
    ((ae_restrict_iff' hm).mpr (.of_forall hbound))).trans ?_
  have hmono : ∫ x in Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) L, g x ≤
      ∫ x in Set.pi Set.univ fun _ : Fin m => Set.Ioi (0 : ℝ), g x := by
    refine setIntegral_mono_set hg ?_ (.of_forall fun _ hx => hsub hx)
    filter_upwards [ae_restrict_mem hm'] with x hx
    exact Finset.prod_nonneg fun j _ => by
      have : 0 < x j := hx j (Set.mem_univ j)
      positivity
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq ?_
  ring

/-- **A face at a large scale.** Let `g (t)` be the factor of the time differentials of the edges
other than `e` times `f (t / (1 + t))`, for positive times. Let `‖f u‖ ∏_j u_j ≤ C √u_i` for every
`i` and all `u` in the unit cube for which `u_e` is the largest time and at least one half. If all
edges have positive dimension, the integral of `g` over the face `t_e = L` of the cube of side `L`
tends to zero for `L → ∞`. -/
theorem tendsto_face_large (e : Fin (m+1)) {H T : Fin (m+1) → ℕ} (hd : ∀ j, 0 < H j + T j)
    (q : Fin k → Fin (m+1)) {f g : (Fin (m+1) → ℝ) → ℂ}
    (hg : ∀ t, (∀ j, 0 < t j) →
      g t = (heatFactor H T q (Finset.univ.erase e) (heatRatio t) : ℂ) * f (heatTimes t))
    {C : ℝ} (hf : ∀ u ∈ timeCube (m+1), (∀ j, u j ≤ u e) → 1/2 ≤ u e → ∀ i,
      ‖f u‖ * ∏ j, u j ≤ C * √(u i)) :
    Tendsto (fun L : ℝ => ∫ x in Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) L,
      g (Fin.insertNth (α := fun _ => ℝ) e L x)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_norm_integral_face_le (V := ℂ) e (abs_nonneg C)
  have h0 : Tendsto (fun L : ℝ => B * √((1+L)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => (1+L)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul B
    rwa [Real.sqrt_zero, mul_zero] at h2
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop 1] with L hL
  refine hB L _ hL fun x hx i => ?_
  have hT := insertNth_pos e (one_pos.trans_le hL) fun j => (hx j (Set.mem_univ j)).1
  have hw := heatFactor_bounds hd q (Finset.univ.erase e) (fun j => (heatRatio_pos hT j).le)
    (heatRatio_le_one hT)
  have hmax : ∀ j, heatTimes (Fin.insertNth (α := fun _ => ℝ) e L x) j ≤
      heatTimes (Fin.insertNth (α := fun _ => ℝ) e L x) e := by
    intro j
    refine heatTimes_mono hT ?_
    revert j
    rw [Fin.forall_iff_succAbove e]
    refine ⟨le_rfl, fun j => ?_⟩
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact (hx j (Set.mem_univ j)).2
  have hhalf : 1/2 ≤ heatTimes (Fin.insertNth (α := fun _ => ℝ) e L x) e := by
    rw [heatTimes, Fin.insertNth_apply_same, div_le_div_iff₀ two_pos (by linarith)]
    linarith
  have hb := (hf _ (heatTimes_mem hT) hmax hhalf i).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))
  dsimp only
  rw [hg _ hT, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.1, mul_assoc]
  refine (mul_le_mul hw.2 hb (mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun j _ => (heatTimes_pos hT j).le)) (hw.1.trans hw.2)).trans_eq ?_
  ring

/-- The same for a function with the bounds of the integrals over the positions of a graph. -/
theorem Graph.Defect.Majorized.tendsto_face_large {f g : Graph.Defect.Times (m+1) → ℂ}
    (hf : Graph.Defect.Majorized f) (e : Fin (m+1)) {H T : Fin (m+1) → ℕ}
    (hd : ∀ j, 0 < H j + T j) (q : Fin k → Fin (m+1))
    (hg : ∀ t, (∀ j, 0 < t j) →
      g t = (heatFactor H T q (Finset.univ.erase e) (heatRatio t) : ℂ) * f (heatTimes t)) :
    Tendsto (fun L : ℝ => ∫ x in Graph.Defect.cube m L,
      g (Fin.insertNth (α := fun _ => ℝ) e L x)) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := hf.2
  exact HTProof.tendsto_face_large e hd q hg fun u hu _ _ i => hC u hu i

end Estimate

end HTProof
end
