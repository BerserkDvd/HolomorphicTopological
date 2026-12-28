module

public import HTProof.Universal.GraphRotation
public import HTProof.Universal.GraphShift
public import HTProof.Analysis.ExpSeries
public import HTProof.Analysis.MomentPolynomial

/-!
# Statement U4(c): the degrees in the momenta and the shifts

Layer U of `SPEC.md`, section 3.3. No field appears here.

The graph integrand is `exp(λ·x - z·y)` times the integrand at `λ = z = 0`, where
`λ·x = ∑_v λ_v · x_v` (`lamDot`) and `z·y = ∑_e z_e · y_e` (`Graph.zDot`). `Graph.moment` is
the integral over the positions of the integrand at `λ = z = 0` times
`(λ·x)^j / j! · (-z·y)^k / k!`. It is homogeneous of degree `j` in `λ` and `k` in `z`
(`Graph.moment_smul`).

* `Graph.omega_coeff_hasSum`: for a connected graph, each coefficient of `ω_Γ(λ, z)` is the sum
  over the pairs `(j, k)` of the moments.
* `Graph.moment_eq_zero`: the moment of `(j, k)` vanishes unless `j + H n = k + H m`.

* `Graph.moment_polynomial`: the moment of `(j, k)` is the value at `(λ, z)` of a homogeneous
  polynomial of degree `j + k`.

So the part of `ω_Γ(λ, z)` of degree `k` in `z` is a polynomial of degree `k + H (m - n)` in
`λ`. The second statement is the invariance of the moment under the rotation `x^ℂ ↦ ζ x^ℂ`,
which multiplies it by `ζ^(j + H n) ζ̄^(k + H m)`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The exponent of the plane wave: `λ·x = ∑_v λ_v · x_v`. -/
noncomputable def lamDot (lam : Fin n → Fin H → ℂ) (p : GraphSpace n m H T) : ℂ :=
  ∑ v, ∑ a, lam v a * (p.1 v).1 a

/-- The pairing of the shifts with the functions `y` of the edges: `z·y = ∑_e z_e · y_e`. -/
noncomputable def Graph.zDot (G : Graph (n + 1) m) (z : Fin m → Fin H → ℂ)
    (p : GraphSpace n m H T) : ℂ :=
  ∑ e, ∑ a, z e a * yCoord a (G.anchoredEdgeMap e p)

theorem weightAt_eq_zero_mul (z : Fin H → ℂ) (q : SpaceTime H T) :
    weightAt z q = weightAt 0 q * exp (-(∑ a, z a * yCoord a q)) := by
  simp only [weightAt, Pi.zero_apply, add_zero]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- The weight of the graph integrand is the weight at `λ = z = 0` times `exp(λ·x - z·y)`. -/
theorem Graph.anchoredWeight_eq_zero_mul (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (p : GraphSpace n m H T) :
    G.anchoredWeight lam z p = G.anchoredWeight 0 0 p * exp (lamDot lam p - G.zDot z p) := by
  have h0 : planeWave (0 : Fin n → Fin H → ℂ) p = 1 := by simp [planeWave]
  have h : ∀ e, weightAt (z e) (G.anchoredEdgeMap e p)
      = weightAt ((0 : Fin m → Fin H → ℂ) e) (G.anchoredEdgeMap e p)
        * exp (-(∑ a, z e a * yCoord a (G.anchoredEdgeMap e p))) := fun e =>
    weightAt_eq_zero_mul (z e) _
  have hexp : exp (lamDot lam p - G.zDot z p)
      = planeWave lam p * ∏ e, exp (-(∑ a, z e a * yCoord a (G.anchoredEdgeMap e p))) := by
    rw [← Complex.exp_sum, Finset.sum_neg_distrib, planeWave, ← Complex.exp_add, sub_eq_add_neg]
    rfl
  simp only [Graph.anchoredWeight, h0, one_mul, h, Finset.prod_mul_distrib, hexp]
  ring

/-- The graph integrand is `exp(λ·x - z·y)` times the integrand at `λ = z = 0`. -/
theorem Graph.anchoredForm_eq_exp_smul (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (p : GraphSpace n m H T) :
    G.anchoredForm lam z p = exp (lamDot lam p - G.zDot z p) • G.anchoredForm 0 0 p := by
  rw [G.anchoredForm_eq_smul, G.anchoredForm_eq_smul 0 0, G.anchoredWeight_eq_zero_mul,
    smul_smul, mul_comm]

theorem norm_lamDot_le (lam : Fin n → Fin H → ℂ) (p : GraphSpace n m H T) :
    ‖lamDot lam p‖ ≤ (∑ v, ∑ a, ‖lam v a‖) * ‖p.1‖ := by
  rw [lamDot, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (((norm_le_pi_norm (p.1 v).1 a).trans (norm_fst_le (p.1 v))).trans
      (norm_le_pi_norm p.1 v)) (norm_nonneg _)

/-- The pairing `z·y` grows at most linearly in the positions. -/
theorem Graph.norm_zDot_le (G : Graph (n + 1) m) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) :
    ∃ A : ℝ, ∀ x : Fin n → Space H T, ‖G.zDot z (x, t)‖ ≤ A * ‖x‖ := by
  refine ⟨∑ e, ∑ a, ‖z e a‖ * (‖G.anchoredDiff (H := H) (T := T)‖ / t e), fun x => ?_⟩
  rw [Graph.zDot, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hy : ‖yCoord a (G.anchoredEdgeMap e (x, t))‖
      ≤ ‖G.anchoredDiff (H := H) (T := T)‖ / t e * ‖x‖ := by
    have h1 : ‖yCoord a (G.anchoredEdgeMap e (x, t))‖ ≤ ‖G.anchoredDiff x e‖ / t e :=
      norm_yCoord_le a (q := G.anchoredEdgeMap e (x, t)) (ht e)
    refine h1.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((norm_le_pi_norm (G.anchoredDiff x) e).trans
      ((G.anchoredDiff (H := H) (T := T)).le_opNorm x)) (ht e).le
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

theorem poly1_lamDot (lam : Fin n → Fin H → ℂ) :
    Poly1 (posTimes m) (lamDot (m := m) (T := T) lam) :=
  Poly1.sum _ _ fun v _ => Poly1.sum _ _ fun a _ =>
    (Poly1.linear (posCoord v a)).const_mul (lam v a)

theorem Graph.poly1_zDot (G : Graph (n + 1) m) (z : Fin m → Fin H → ℂ) :
    Poly1 (posTimes m) (G.zDot (H := H) (T := T) z) :=
  Poly1.sum _ _ fun e _ => Poly1.sum _ _ fun a _ =>
    (poly2_yCoord (G.anchoredEdgeMap e) e (fun _ => rfl) a).1.const_mul _

/-- For a connected graph, a constant linear functional of the integrand at `λ = z = 0` has a
Gaussian bound in the positions. -/
theorem Graph.gauss1_zeroIntegrand (G : Graph (n + 1) m) (hG : G.Connected)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) :
    Gauss1 (posTimes m) (fun p : GraphSpace n m H T => l (G.anchoredForm 0 0 p)) := by
  have h := (G.gauss1_anchoredWeight (H := H) (T := T) hG 0 0).mul_poly1
    ((G.polyCoeff_anchoredForms (H := H) (T := T)).linear_apply l)
  have hfun : (fun p : GraphSpace n m H T => l (G.anchoredForm 0 0 p))
      = fun p => G.anchoredWeight 0 0 p * l (G.anchoredForms p) := by
    funext p
    rw [G.anchoredForm_eq_smul, map_smul, smul_eq_mul]
  rw [hfun]
  exact h

/-- The moment of bidegree `(j, k)`: the integral over the positions of the integrand at
`λ = z = 0` under the functional `l`, times `(λ·x)^j / j! · (-z·y)^k / k!`. -/
noncomputable def Graph.moment (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (t : Fin m → ℝ) (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ)
    (j k : ℕ) : ℂ :=
  ∫ x : Fin n → Space H T, l (G.anchoredForm 0 0 (x, t))
    * (lamDot lam ((x, t) : GraphSpace n m H T) ^ j / (j.factorial : ℂ)
      * ((-G.zDot z ((x, t) : GraphSpace n m H T)) ^ k / (k.factorial : ℂ)))

/-- For a connected graph, the integral of the integrand is the sum of the moments. -/
theorem Graph.hasSum_moment (G : Graph (n + 1) m) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) :
    HasSum (fun jk : ℕ × ℕ => G.moment lam z t l jk.1 jk.2)
      (∫ x : Fin n → Space H T, l (G.anchoredForm lam z (x, t))) := by
  have hg := G.gauss1_zeroIntegrand (H := H) (T := T) hG l
  have hwc : Continuous fun x : Fin n → Space H T => l (G.anchoredForm 0 0 (x, t)) :=
    continuous_fibre_of_differentiableAt fun x => hg.1 x t ht
  have hαc : Continuous fun x : Fin n → Space H T =>
      lamDot lam ((x, t) : GraphSpace n m H T) :=
    continuous_fibre_of_differentiableAt fun x => (poly1_lamDot lam).1 x t ht
  have hβc : Continuous fun x : Fin n → Space H T =>
      -G.zDot z ((x, t) : GraphSpace n m H T) :=
    (continuous_fibre_of_differentiableAt fun x => (G.poly1_zDot z).1 x t ht).neg
  obtain ⟨B, c, C, hc, hb⟩ :=
    (hg.2 {t} isCompact_singleton (Set.singleton_subset_iff.mpr ht)).1
  obtain ⟨A, hA⟩ := G.norm_zDot_le (H := H) (T := T) z ht
  have hint : Integrable (fun x : Fin n → Space H T => ‖l (G.anchoredForm 0 0 (x, t))‖
      * Real.exp (‖lamDot lam ((x, t) : GraphSpace n m H T)‖
        + ‖-G.zDot z ((x, t) : GraphSpace n m H T)‖)) volume := by
    refine ((integrable_exp_norm volume (B + (∑ v, ∑ a, ‖lam v a‖) + A) hc).const_mul |C|).mono'
      (hwc.norm.mul (Real.continuous_exp.comp (hαc.norm.add hβc.norm))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 : ‖l (G.anchoredForm 0 0 (x, t))‖ ≤ |C| * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) :=
      (hb x t (Set.mem_singleton t)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    have h2 : ‖lamDot lam ((x, t) : GraphSpace n m H T)‖
        + ‖-G.zDot z ((x, t) : GraphSpace n m H T)‖
        ≤ ((∑ v, ∑ a, ‖lam v a‖) + A) * ‖x‖ := by
      rw [norm_neg, add_mul]
      exact add_le_add (norm_lamDot_le lam (x, t)) (hA x)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    calc ‖l (G.anchoredForm 0 0 (x, t))‖
          * Real.exp (‖lamDot lam ((x, t) : GraphSpace n m H T)‖
            + ‖-G.zDot z ((x, t) : GraphSpace n m H T)‖)
        ≤ (|C| * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2))
          * Real.exp (((∑ v, ∑ a, ‖lam v a‖) + A) * ‖x‖) :=
          mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le
            (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      _ = |C| * Real.exp ((B + (∑ v, ∑ a, ‖lam v a‖) + A) * ‖x‖ - c * ‖x‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have h := hasSum_integral_exp_add volume hwc.aestronglyMeasurable hαc.aestronglyMeasurable
    hβc.aestronglyMeasurable hint
  have hrhs : (fun x : Fin n → Space H T => l (G.anchoredForm 0 0 (x, t))
        * exp (lamDot lam ((x, t) : GraphSpace n m H T)
          + -G.zDot z ((x, t) : GraphSpace n m H T)))
      = fun x => l (G.anchoredForm lam z (x, t)) := by
    funext x
    rw [G.anchoredForm_eq_exp_smul lam z, map_smul, smul_eq_mul, sub_eq_add_neg, mul_comm]
  rw [hrhs] at h
  exact h

theorem lamDot_smul (c : ℂ) (lam : Fin n → Fin H → ℂ) (p : GraphSpace n m H T) :
    lamDot (c • lam) p = c * lamDot lam p := by
  simp only [lamDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem Graph.zDot_smul (G : Graph (n + 1) m) (c : ℂ) (z : Fin m → Fin H → ℂ)
    (p : GraphSpace n m H T) : G.zDot (c • z) p = c * G.zDot z p := by
  simp only [Graph.zDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The moment of bidegree `(j, k)` is homogeneous of degree `j` in the momenta and of degree
`k` in the shifts. -/
theorem Graph.moment_smul (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (t : Fin m → ℝ) (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ)
    (j k : ℕ) (a b : ℂ) :
    G.moment (a • lam) (b • z) t l j k = a ^ j * b ^ k * G.moment lam z t l j k := by
  simp only [Graph.moment, lamDot_smul, G.zDot_smul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h : -(b * G.zDot z ((x, t) : GraphSpace n m H T))
      = b * -G.zDot z ((x, t) : GraphSpace n m H T) := by ring
  simp only [h, mul_pow]
  ring

theorem lamDot_rotG (lam : Fin n → Fin H → ℂ) (ζ : ℂ) (p : GraphSpace n m H T) :
    lamDot lam (rotG ζ p) = ζ * lamDot lam p := by
  simp only [lamDot, rotG_apply, rotS_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem Graph.zDot_rotG (G : Graph (n + 1) m) (z : Fin m → Fin H → ℂ) (ζ : ℂ)
    (p : GraphSpace n m H T) : G.zDot z (rotG ζ p) = (starRingEnd ℂ) ζ * G.zDot z p := by
  have h : ∀ e a, yCoord a (G.anchoredEdgeMap e (rotG ζ p))
      = (starRingEnd ℂ) ζ * yCoord a (G.anchoredEdgeMap e p) := fun e a => by
    have h1 : G.anchoredEdgeMap e (rotG ζ p) = rotST ζ (G.anchoredEdgeMap e p) :=
      DFunLike.congr_fun (G.anchoredEdgeMap_comp_rotG e ζ) p
    rw [h1, yCoord_rotST]
  simp only [Graph.zDot, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- For `p ≠ q` there is `ζ` of modulus one with `ζ^p ζ̄^q = -1`. -/
theorem exists_unit_pow_eq_neg_one {p q : ℕ} (h : p ≠ q) :
    ∃ ζ : ℂ, ζ * (starRingEnd ℂ) ζ = 1 ∧ ζ ^ p * (starRingEnd ℂ) ζ ^ q = -1 := by
  have key : ∀ d : ℕ, 0 < d → ∃ ζ : ℂ, ζ * (starRingEnd ℂ) ζ = 1 ∧ ζ ^ d = -1 := by
    intro d hd
    refine ⟨Complex.exp (((Real.pi / d : ℝ) : ℂ) * Complex.I), ?_, ?_⟩
    · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      simp
    · rw [← Complex.exp_nat_mul]
      have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have h1 : (d : ℂ) * (((Real.pi / d : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
        push_cast
        field_simp
      rw [h1, Complex.exp_pi_mul_I]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · obtain ⟨d, hd0, rfl⟩ : ∃ d, 0 < d ∧ q = p + d := ⟨q - p, by omega, by omega⟩
    obtain ⟨ζ, hζ, hd⟩ := key d hd0
    refine ⟨ζ, hζ, ?_⟩
    rw [pow_add, ← mul_assoc, ← mul_pow, hζ, one_pow, one_mul, ← map_pow, hd]
    simp
  · obtain ⟨d, hd0, rfl⟩ : ∃ d, 0 < d ∧ p = q + d := ⟨p - q, by omega, by omega⟩
    obtain ⟨ζ, hζ, hd⟩ := key d hd0
    refine ⟨ζ, hζ, ?_⟩
    rw [pow_add, mul_right_comm, ← mul_pow, hζ, one_pow, one_mul, hd]

/-- The rotation `x^ℂ ↦ ζ x^ℂ` multiplies the moment of bidegree `(j, k)` by
`ζ^(j + H n) ζ̄^(k + H m)`, and it does not change the integral. -/
theorem Graph.moment_rot (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) (K : Finset (Fin m))
    (j k : ℕ) {ζ : ℂ} (hζ : ζ * (starRingEnd ℂ) ζ = 1) :
    G.moment lam z t (Grassmann.coeff K ∘ₗ fibreMap n m H T) j k
      = (ζ ^ (j + H * n) * (starRingEnd ℂ) ζ ^ (k + H * m))
        * G.moment lam z t (Grassmann.coeff K ∘ₗ fibreMap n m H T) j k := by
  have hinv : ((starRingEnd ℂ) ζ)⁻¹ = ζ :=
    inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hζ)
  have hdet : |LinearMap.det ((rotPosEquiv (n := n) (H := H) (T := T) hζ :
      (Fin n → Space H T) ≃ₗ[ℝ] (Fin n → Space H T)) :
      (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T))| = 1 := abs_det_rotPos hζ
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → Space H T) → ℂ, g = fun x =>
      (Grassmann.coeff K ∘ₗ fibreMap n m H T) (G.anchoredForm 0 0 (x, t))
        * (lamDot lam ((x, t) : GraphSpace n m H T) ^ j / (j.factorial : ℂ)
          * ((-G.zDot z ((x, t) : GraphSpace n m H T)) ^ k / (k.factorial : ℂ))) := ⟨_, rfl⟩
  have hmom : G.moment lam z t (Grassmann.coeff K ∘ₗ fibreMap n m H T) j k = ∫ x, g x := by
    rw [hg]
    rfl
  have hrot : ∀ x, g (rotPosEquiv hζ x)
      = (ζ ^ (j + H * n) * (starRingEnd ℂ) ζ ^ (k + H * m)) * g x := by
    intro x
    have hpt : ((rotPosEquiv hζ x, t) : GraphSpace n m H T) = rotG ζ (x, t) := rfl
    have hF := G.anchoredForm_rotG hζ (0 : Fin n → Fin H → ℂ) (0 : Fin m → Fin H → ℂ)
      (p := (x, t)) ht
    rw [smul_zero, smul_zero] at hF
    have hl : (Grassmann.coeff K ∘ₗ fibreMap n m H T) (G.anchoredForm 0 0 (rotG ζ (x, t)))
        = ((starRingEnd ℂ) ζ ^ (H * m) * ζ ^ (H * n))
          * (Grassmann.coeff K ∘ₗ fibreMap n m H T) (G.anchoredForm 0 0 (x, t)) := by
      rw [hF, LinearMap.comp_apply, LinearMap.comp_apply, map_smul, fibreMap_rot, hinv,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    have hneg : -((starRingEnd ℂ) ζ * G.zDot z ((x, t) : GraphSpace n m H T))
        = (starRingEnd ℂ) ζ * -G.zDot z ((x, t) : GraphSpace n m H T) := by ring
    rw [hg]
    simp only [hpt, hl, lamDot_rotG, G.zDot_rotG, hneg, mul_pow, pow_add]
    ring
  have hI : ∫ x, g x = (ζ ^ (j + H * n) * (starRingEnd ℂ) ζ ^ (k + H * m)) * ∫ x, g x := by
    calc ∫ x, g x = ∫ x, g (rotPosEquiv hζ x) :=
          (HTProof.integral_comp_linearEquiv volume (rotPosEquiv hζ) hdet g).symm
      _ = ∫ x, (ζ ^ (j + H * n) * (starRingEnd ℂ) ζ ^ (k + H * m)) * g x := by
          simp only [hrot]
      _ = (ζ ^ (j + H * n) * (starRingEnd ℂ) ζ ^ (k + H * m)) * ∫ x, g x :=
          integral_const_mul _ _
  rw [hmom]
  exact hI

/-- **The moments off the diagonal vanish**: the moment of bidegree `(j, k)` is zero unless
`j + H n = k + H m`, where all Schwinger times are positive. -/
theorem Graph.moment_eq_zero (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) (K : Finset (Fin m))
    {j k : ℕ} (h : j + H * n ≠ k + H * m) :
    G.moment lam z t (Grassmann.coeff K ∘ₗ fibreMap n m H T) j k = 0 := by
  obtain ⟨ζ, hζ, hpow⟩ := exists_unit_pow_eq_neg_one h
  have h1 := G.moment_rot (T := T) lam z ht K j k hζ
  rw [hpow] at h1
  have h2 : (2 : ℂ) * G.moment lam z t (Grassmann.coeff K ∘ₗ fibreMap n m H T) j k = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Statement U4(c) of `SPEC.md`, the degrees.** For a connected graph, each coefficient of
`ω_Γ(a λ, b z)` is the sum over the pairs `(j, k)` of `a^j b^k` times the moment of bidegree
`(j, k)` of `(λ, z)`, where all Schwinger times are positive. By `Graph.moment_eq_zero` only
the pairs with `j + H n = k + H m` contribute. -/
theorem Graph.omega_coeff_hasSum (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (K : Finset (Fin m)) (a b : ℂ) :
    HasSum (fun jk : ℕ × ℕ => a ^ jk.1 * b ^ jk.2
        * G.moment lam z t (Grassmann.coeff K ∘ₗ fibreMap n m H T) jk.1 jk.2)
      (Grassmann.coeff K (G.omega T (a • lam) (b • z) t)) := by
  have h := G.hasSum_moment hG (a • lam) (b • z) ht (Grassmann.coeff K ∘ₗ fibreMap n m H T)
  have hcoeff : Grassmann.coeff K (G.omega T (a • lam) (b • z) t)
      = ∫ x : Fin n → Space H T, (Grassmann.coeff K ∘ₗ fibreMap n m H T)
          (G.anchoredForm (a • lam) (b • z) (x, t)) := by
    rw [Graph.omega, fibreIntegral_eq_fibre]
    exact Grassmann.coeff_integral volume _ K
  rw [hcoeff]
  simp only [G.moment_smul] at h
  exact h

/-- A function `y` along an edge grows at most linearly in the positions. -/
theorem Graph.norm_yCoord_anchored_le (G : Graph (n + 1) m) (e : Fin m) (a : Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) (x : Fin n → Space H T) :
    ‖yCoord a (G.anchoredEdgeMap e (x, t))‖
      ≤ ‖G.anchoredDiff (H := H) (T := T)‖ / t e * ‖x‖ := by
  have h1 : ‖yCoord a (G.anchoredEdgeMap e (x, t))‖ ≤ ‖G.anchoredDiff x e‖ / t e :=
    norm_yCoord_le a (q := G.anchoredEdgeMap e (x, t)) (ht e)
  refine h1.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((norm_le_pi_norm (G.anchoredDiff x) e).trans
    ((G.anchoredDiff (H := H) (T := T)).le_opNorm x)) (ht e).le

/-- The variables of the moments: the components of the momenta and of the shifts. -/
abbrev MomentVar (n m H : ℕ) : Type := (Fin n × Fin H) ⊕ (Fin m × Fin H)

/-- The momenta and the shifts as one family of variables. -/
def momentVars (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) : MomentVar n m H → ℂ :=
  Sum.elim (fun i => lam i.1 i.2) (fun i => z i.1 i.2)

/-- **The moments are polynomials.** For a connected graph, the moment of bidegree `(j, k)` is
the value at the momenta and the shifts of a homogeneous polynomial of degree `j + k`. With
`Graph.moment_smul` it has degree `j` in the momenta and `k` in the shifts. -/
theorem Graph.moment_polynomial (G : Graph (n + 1) m) (hG : G.Connected) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (j k : ℕ) :
    ∃ P : MvPolynomial (MomentVar n m H) ℂ, P.IsHomogeneous (j + k) ∧
      ∀ (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ),
        G.moment lam z t l j k = MvPolynomial.eval (momentVars lam z) P := by
  -- the functions paired with the variables
  obtain ⟨g, hgdef⟩ : ∃ g : MomentVar n m H → (Fin n → Space H T) → ℂ,
      g = Sum.elim (fun i x => (x i.1).1 i.2)
        (fun i x => -yCoord i.2 (G.anchoredEdgeMap i.1 ((x, t) : GraphSpace n m H T))) :=
    ⟨_, rfl⟩
  have hg : ∀ i, Continuous (g i) := by
    rw [hgdef]
    rintro (⟨v, a⟩ | ⟨e, a⟩)
    · change Continuous fun x : Fin n → Space H T => (x v).1 a
      fun_prop
    · exact (continuous_fibre_of_differentiableAt fun x =>
        (poly2_yCoord (G.anchoredEdgeMap (H := H) (T := T) e) e (fun _ => rfl) a).1.1 x t
          ht).neg
  have hglin : ∀ i, ∃ A : ℝ, ∀ x, ‖g i x‖ ≤ A * ‖x‖ := by
    rw [hgdef]
    rintro (⟨v, a⟩ | ⟨e, a⟩)
    · refine ⟨1, fun x => ?_⟩
      rw [one_mul]
      exact ((norm_le_pi_norm (x v).1 a).trans (norm_fst_le (x v))).trans
        (norm_le_pi_norm x v)
    · refine ⟨‖G.anchoredDiff (H := H) (T := T)‖ / t e, fun x => ?_⟩
      change ‖-yCoord a (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T))‖ ≤ _
      rw [norm_neg]
      exact G.norm_yCoord_anchored_le e a ht x
  choose A hA using hglin
  have hGsum : ∀ x, ∑ i, ‖g i x‖ ≤ (∑ i, A i) * ‖x‖ := fun x => by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hA i x
  -- the weight
  have hgauss := G.gauss1_zeroIntegrand (H := H) (T := T) hG l
  obtain ⟨B, c, C, hc, hb⟩ :=
    (hgauss.2 {t} isCompact_singleton (Set.singleton_subset_iff.mpr ht)).1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = ((j.factorial : ℂ) * (k.factorial : ℂ))⁻¹ := ⟨_, rfl⟩
  have hwc : Continuous fun x : Fin n → Space H T => l (G.anchoredForm 0 0 (x, t)) * κ :=
    (continuous_fibre_of_differentiableAt fun x => hgauss.1 x t ht).mul continuous_const
  have hK : ∀ d : ℕ, Integrable (fun x : Fin n → Space H T =>
      ‖l (G.anchoredForm 0 0 (x, t)) * κ‖ * (∑ i, ‖g i x‖) ^ d) volume := by
    intro d
    refine ((integrable_exp_norm volume (B + (d : ℝ)) hc).const_mul
      (|C| * ‖κ‖ * |∑ i, A i| ^ d)).mono'
      (hwc.norm.mul ((continuous_finsetSum _ fun i _ => (hg i).norm).pow d)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have hG0 : 0 ≤ ∑ i, ‖g i x‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have h1 : ‖l (G.anchoredForm 0 0 (x, t))‖ ≤ |C| * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) :=
      (hb x t (Set.mem_singleton t)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    have h2 : (∑ i, ‖g i x‖) ^ d ≤ |∑ i, A i| ^ d * Real.exp (d * ‖x‖) := by
      have h3 : ∑ i, ‖g i x‖ ≤ |∑ i, A i| * (1 + ‖x‖) :=
        (hGsum x).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) (abs_nonneg _)))
      calc (∑ i, ‖g i x‖) ^ d ≤ (|∑ i, A i| * (1 + ‖x‖)) ^ d := pow_le_pow_left₀ hG0 h3 d
        _ = |∑ i, A i| ^ d * (1 + ‖x‖) ^ d := mul_pow _ _ _
        _ ≤ |∑ i, A i| ^ d * Real.exp (d * ‖x‖) :=
            mul_le_mul_of_nonneg_left (one_add_norm_pow_le_exp x d)
              (pow_nonneg (abs_nonneg _) d)
    have hexp : Real.exp ((B + (d : ℝ)) * ‖x‖ - c * ‖x‖ ^ 2)
        = Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) * Real.exp (d * ‖x‖) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hG0 d)), norm_mul, hexp]
    calc ‖l (G.anchoredForm 0 0 (x, t))‖ * ‖κ‖ * (∑ i, ‖g i x‖) ^ d
        ≤ (|C| * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)) * ‖κ‖
          * (|∑ i, A i| ^ d * Real.exp (d * ‖x‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (pow_nonneg hG0 d)
            (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (norm_nonneg _))
      _ = |C| * ‖κ‖ * |∑ i, A i| ^ d
          * (Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) * Real.exp (d * ‖x‖)) := by ring
  -- the rows of the linear forms: `j` times the momenta, `k` times the shifts
  obtain ⟨-, P, hP, heval⟩ := polynomial_integral_prod volume g hg
    (List.replicate j (Sum.elim (fun _ => (1 : ℂ)) (fun _ => 0) : MomentVar n m H → ℂ)
      ++ List.replicate k (Sum.elim (fun _ => (0 : ℂ)) (fun _ => 1) : MomentVar n m H → ℂ))
    (fun x => l (G.anchoredForm 0 0 (x, t)) * κ) hwc hK
  refine ⟨P, by simpa using hP, fun lam z => ?_⟩
  rw [Graph.moment, ← heval (momentVars lam z)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hA' : ∑ i, (Sum.elim (fun _ => (1 : ℂ)) (fun _ => 0) : MomentVar n m H → ℂ) i
      * momentVars lam z i * g i x = lamDot lam ((x, t) : GraphSpace n m H T) := by
    rw [hgdef, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [momentVars, lamDot]
  have hB' : ∑ i, (Sum.elim (fun _ => (0 : ℂ)) (fun _ => 1) : MomentVar n m H → ℂ) i
      * momentVars lam z i * g i x = -G.zDot z ((x, t) : GraphSpace n m H T) := by
    rw [hgdef, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [momentVars, Graph.zDot, Finset.sum_neg_distrib]
  simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate, hA',
    hB']
  rw [hκ, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

end HTProof
