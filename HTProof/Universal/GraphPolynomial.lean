module

public import HTProof.Universal.GraphInsert
public import HTProof.Universal.GraphDegree

/-!
# The coefficients in the shifts are polynomials in the momenta

Layer U of `SPEC.md`, section 3.3; statement U4(c) for the coefficients of the series in the
shifts, and a step towards statement U7. No field appears here.

`Graph.coeff_omegaD_polynomial`: for a connected graph with `n + 1` vertices and `m` edges, a
word `q` of length `k` in the shifts and positive Schwinger times, each coefficient of
`∂_z^q ω_Γ(λ, 0)` is the value at `λ` of a homogeneous polynomial of degree `k + H (m - n)`.

The proof expands the plane wave `exp(λ · x)` (`hasSum_lamDot_series`). Each term is a
polynomial in `λ` (`lamDot_moment_polynomial`), and the rotation `x^ℂ ↦ ζ x^ℂ` shows that all
terms but one vanish (`lamDot_moment_eq_zero`).
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ}

/-- The expansion of the plane wave against a function with a Gaussian bound. -/
theorem hasSum_lamDot_series {Wf : GraphSpace n m H T → ℂ} (hW : Gauss1 (posTimes m) Wf)
    (lam : Fin n → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    HasSum (fun j : ℕ => ∫ x : Fin n → Space H T, Wf (x, t)
        * (lamDot lam ((x, t) : GraphSpace n m H T) ^ j / (j.factorial : ℂ)))
      (∫ x : Fin n → Space H T, Wf (x, t)
        * exp (lamDot lam ((x, t) : GraphSpace n m H T))) := by
  have hwc : Continuous fun x : Fin n → Space H T => Wf (x, t) :=
    continuous_fibre_of_differentiableAt fun x => hW.1 x t ht
  have hαc : Continuous fun x : Fin n → Space H T =>
      lamDot lam ((x, t) : GraphSpace n m H T) :=
    continuous_fibre_of_differentiableAt fun x => (poly1_lamDot lam).1 x t ht
  obtain ⟨B, c, C, hc, hb⟩ :=
    (hW.2 {t} isCompact_singleton (Set.singleton_subset_iff.mpr ht)).1
  have hint : Integrable (fun x : Fin n → Space H T => ‖Wf (x, t)‖
      * Real.exp (‖lamDot lam ((x, t) : GraphSpace n m H T)‖ + ‖(0 : ℂ)‖)) volume := by
    refine ((integrable_exp_norm volume (B + ∑ v, ∑ a, ‖lam v a‖) hc).const_mul |C|).mono'
      (hwc.norm.mul (Real.continuous_exp.comp
        (hαc.norm.add continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 : ‖Wf (x, t)‖ ≤ |C| * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) :=
      (hb x t (Set.mem_singleton t)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    have h2 : ‖lamDot lam ((x, t) : GraphSpace n m H T)‖ + ‖(0 : ℂ)‖
        ≤ (∑ v, ∑ a, ‖lam v a‖) * ‖x‖ := by
      rw [norm_zero, add_zero]
      exact norm_lamDot_le lam (x, t)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    calc ‖Wf (x, t)‖
          * Real.exp (‖lamDot lam ((x, t) : GraphSpace n m H T)‖ + ‖(0 : ℂ)‖)
        ≤ (|C| * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2))
          * Real.exp ((∑ v, ∑ a, ‖lam v a‖) * ‖x‖) :=
          mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le
            (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      _ = |C| * Real.exp ((B + ∑ v, ∑ a, ‖lam v a‖) * ‖x‖ - c * ‖x‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have h := hasSum_integral_exp_add volume hwc.aestronglyMeasurable hαc.aestronglyMeasurable
    (continuous_const : Continuous fun _ : Fin n → Space H T => (0 : ℂ)).aestronglyMeasurable
    hint
  have hinner : ∀ j : ℕ, HasSum (fun i : ℕ => ∫ x : Fin n → Space H T, Wf (x, t)
        * (lamDot lam ((x, t) : GraphSpace n m H T) ^ j / (j.factorial : ℂ)
          * ((0 : ℂ) ^ i / (i.factorial : ℂ))))
      (∫ x : Fin n → Space H T, Wf (x, t)
        * (lamDot lam ((x, t) : GraphSpace n m H T) ^ j / (j.factorial : ℂ))) := by
    intro j
    have hs := hasSum_single (0 : ℕ) (f := fun i : ℕ => ∫ x : Fin n → Space H T, Wf (x, t)
        * (lamDot lam ((x, t) : GraphSpace n m H T) ^ j / (j.factorial : ℂ)
          * ((0 : ℂ) ^ i / (i.factorial : ℂ)))) (fun i hi => by simp [zero_pow hi])
    simpa using hs
  have hfib := h.prod_fiberwise hinner
  simpa using hfib

/-- Each term of the expansion of the plane wave is a homogeneous polynomial in the momenta. -/
theorem lamDot_moment_polynomial {Wf : GraphSpace n m H T → ℂ} (hW : Gauss1 (posTimes m) Wf)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) (j : ℕ) :
    ∃ P : MvPolynomial (Fin n × Fin H) ℂ, P.IsHomogeneous j ∧ ∀ lam : Fin n → Fin H → ℂ,
      ∫ x : Fin n → Space H T, Wf (x, t)
          * (lamDot lam ((x, t) : GraphSpace n m H T) ^ j / (j.factorial : ℂ))
        = MvPolynomial.eval (fun i => lam i.1 i.2) P := by
  obtain ⟨g, hgdef⟩ : ∃ g : Fin n × Fin H → (Fin n → Space H T) → ℂ,
      g = fun i x => (x i.1).1 i.2 := ⟨_, rfl⟩
  have hg : ∀ i, Continuous (g i) := by
    rw [hgdef]
    intro i
    change Continuous fun x : Fin n → Space H T => (x i.1).1 i.2
    fun_prop
  have hA : ∀ i x, ‖g i x‖ ≤ ‖x‖ := by
    rw [hgdef]
    intro i x
    exact ((norm_le_pi_norm (x i.1).1 i.2).trans (norm_fst_le (x i.1))).trans
      (norm_le_pi_norm x i.1)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card (Fin n × Fin H) : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Nat.cast_nonneg _
  have hGsum : ∀ x, ∑ i, ‖g i x‖ ≤ N * ‖x‖ := fun x => by
    calc ∑ i, ‖g i x‖ ≤ ∑ _i : Fin n × Fin H, ‖x‖ := Finset.sum_le_sum fun i _ => hA i x
      _ = N * ‖x‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  obtain ⟨B, c, C, hc, hb⟩ :=
    (hW.2 {t} isCompact_singleton (Set.singleton_subset_iff.mpr ht)).1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = ((j.factorial : ℂ))⁻¹ := ⟨_, rfl⟩
  have hwc : Continuous fun x : Fin n → Space H T => Wf (x, t) * κ :=
    (continuous_fibre_of_differentiableAt fun x => hW.1 x t ht).mul continuous_const
  have hK : ∀ d : ℕ, Integrable (fun x : Fin n → Space H T =>
      ‖Wf (x, t) * κ‖ * (∑ i, ‖g i x‖) ^ d) volume := by
    intro d
    refine ((integrable_exp_norm volume (B + (d : ℝ)) hc).const_mul
      (|C| * ‖κ‖ * N ^ d)).mono'
      (hwc.norm.mul ((continuous_finsetSum _ fun i _ => (hg i).norm).pow d)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have hG0 : 0 ≤ ∑ i, ‖g i x‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have h1 : ‖Wf (x, t)‖ ≤ |C| * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) :=
      (hb x t (Set.mem_singleton t)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    have h2 : (∑ i, ‖g i x‖) ^ d ≤ N ^ d * Real.exp (d * ‖x‖) := by
      have h3 : ∑ i, ‖g i x‖ ≤ N * (1 + ‖x‖) :=
        (hGsum x).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) hN0)
      calc (∑ i, ‖g i x‖) ^ d ≤ (N * (1 + ‖x‖)) ^ d := pow_le_pow_left₀ hG0 h3 d
        _ = N ^ d * (1 + ‖x‖) ^ d := mul_pow _ _ _
        _ ≤ N ^ d * Real.exp (d * ‖x‖) :=
            mul_le_mul_of_nonneg_left (one_add_norm_pow_le_exp x d) (pow_nonneg hN0 d)
    have hexp : Real.exp ((B + (d : ℝ)) * ‖x‖ - c * ‖x‖ ^ 2)
        = Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) * Real.exp (d * ‖x‖) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hG0 d)), norm_mul, hexp]
    calc ‖Wf (x, t)‖ * ‖κ‖ * (∑ i, ‖g i x‖) ^ d
        ≤ (|C| * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)) * ‖κ‖
          * (N ^ d * Real.exp (d * ‖x‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (pow_nonneg hG0 d)
            (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (norm_nonneg _))
      _ = |C| * ‖κ‖ * N ^ d
          * (Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) * Real.exp (d * ‖x‖)) := by ring
  obtain ⟨-, P, hP, heval⟩ := polynomial_integral_prod volume g hg
    (List.replicate j (fun _ : Fin n × Fin H => (1 : ℂ))) (fun x => Wf (x, t) * κ) hwc hK
  refine ⟨P, by simpa using hP, fun lam => ?_⟩
  rw [← heval (fun i => lam i.1 i.2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hA' : ∑ i : Fin n × Fin H, (1 : ℂ) * lam i.1 i.2 * g i x
      = lamDot lam ((x, t) : GraphSpace n m H T) := by
    rw [hgdef, Fintype.sum_prod_type]
    simp [lamDot]
  simp only [List.map_replicate, List.prod_replicate, hA']
  rw [hκ, div_eq_mul_inv]
  ring

/-- A term of the expansion of the plane wave vanishes unless its degree matches the weight of
the function under the rotations of the holomorphic coordinates. -/
theorem lamDot_moment_eq_zero {Wf : GraphSpace n m H T → ℂ} {t : Fin m → ℝ} (a b : ℕ)
    (hrot : ∀ ζ : ℂ, ζ * (starRingEnd ℂ) ζ = 1 → ∀ x : Fin n → Space H T,
      Wf (rotG ζ (x, t)) = ((starRingEnd ℂ) ζ ^ a * ζ ^ b) * Wf (x, t))
    (lam : Fin n → Fin H → ℂ) {j : ℕ} (h : j + b ≠ a) :
    ∫ x : Fin n → Space H T, Wf (x, t)
      * (lamDot lam ((x, t) : GraphSpace n m H T) ^ j / (j.factorial : ℂ)) = 0 := by
  obtain ⟨ζ, hζ, hpow⟩ := exists_unit_pow_eq_neg_one h
  have hdet : |LinearMap.det ((rotPosEquiv (n := n) (H := H) (T := T) hζ :
      (Fin n → Space H T) ≃ₗ[ℝ] (Fin n → Space H T)) :
      (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T))| = 1 := abs_det_rotPos hζ
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → Space H T) → ℂ, g = fun x => Wf (x, t)
      * (lamDot lam ((x, t) : GraphSpace n m H T) ^ j / (j.factorial : ℂ)) := ⟨_, rfl⟩
  have hrot' : ∀ x, g (rotPosEquiv hζ x) = (ζ ^ (j + b) * (starRingEnd ℂ) ζ ^ a) * g x := by
    intro x
    have hpt : ((rotPosEquiv hζ x, t) : GraphSpace n m H T) = rotG ζ (x, t) := rfl
    rw [hg]
    simp only [hpt, hrot ζ hζ x, lamDot_rotG, mul_pow, pow_add]
    ring
  have hI : ∫ x, g x = (ζ ^ (j + b) * (starRingEnd ℂ) ζ ^ a) * ∫ x, g x := by
    calc ∫ x, g x = ∫ x, g (rotPosEquiv hζ x) :=
          (HTProof.integral_comp_linearEquiv volume (rotPosEquiv hζ) hdet g).symm
      _ = ∫ x, (ζ ^ (j + b) * (starRingEnd ℂ) ζ ^ a) * g x := by simp only [hrot']
      _ = (ζ ^ (j + b) * (starRingEnd ℂ) ζ ^ a) * ∫ x, g x := integral_const_mul _ _
  rw [hpow] at hI
  have h2 : (2 : ℂ) * ∫ x, g x = 0 := by linear_combination hI
  have h3 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hg] at h3
  exact h3

/-- The factor of a word under a rotation of the holomorphic coordinates. -/
theorem Graph.zFactor_rotG (G : Graph (n + 1) m) (q : Fin k → Fin m × Fin H) (ζ : ℂ)
    (p : GraphSpace n m H T) :
    G.zFactor q (rotG ζ p) = (starRingEnd ℂ) ζ ^ k * G.zFactor q p := by
  have hy : ∀ i : Fin k, -yCoord (q i).2 (G.anchoredEdgeMap (q i).1 (rotG ζ p))
      = (starRingEnd ℂ) ζ * -yCoord (q i).2 (G.anchoredEdgeMap (q i).1 p) := fun i => by
    have h1 : G.anchoredEdgeMap (q i).1 (rotG ζ p) = rotST ζ (G.anchoredEdgeMap (q i).1 p) :=
      DFunLike.congr_fun (G.anchoredEdgeMap_comp_rotG (q i).1 ζ) p
    rw [h1, yCoord_rotST]
    ring
  simp only [Graph.zFactor, hy, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- **Statement U4(c) of `SPEC.md` for the coefficients in the shifts.** For a connected graph
and a word `q` of length `k`, each coefficient of `∂_z^q ω_Γ(λ, 0)` at positive Schwinger times
is the value at `λ` of a homogeneous polynomial of degree `k + H m - H n`. -/
theorem Graph.coeff_omegaD_polynomial (G : Graph (n + 1) m) (hG : G.Connected) (T : ℕ)
    (K : Finset (Fin m)) (q : Fin k → Fin m × Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    ∃ P : MvPolynomial (Fin n × Fin H) ℂ, P.IsHomogeneous (k + H * m - H * n) ∧
      ∀ lam : Fin n → Fin H → ℂ, Grassmann.coeff K (G.omegaD T lam 0 q t)
        = MvPolynomial.eval (fun i => lam i.1 i.2) P := by
  obtain ⟨Wf, hWf⟩ : ∃ Wf : GraphSpace n m H T → ℂ, Wf = fun p => G.zFactor q p
      * (Grassmann.coeff K ∘ₗ fibreMap n m H T) (G.anchoredForm 0 0 p) := ⟨_, rfl⟩
  have hW : Gauss1 (posTimes m) Wf := by
    rw [hWf]
    exact G.gauss1_insert hG 0 0 _ q
  have hrot : ∀ ζ : ℂ, ζ * (starRingEnd ℂ) ζ = 1 → ∀ x : Fin n → Space H T,
      Wf (rotG ζ (x, t)) = ((starRingEnd ℂ) ζ ^ (k + H * m) * ζ ^ (H * n)) * Wf (x, t) := by
    intro ζ hζ x
    have hinv : ((starRingEnd ℂ) ζ)⁻¹ = ζ :=
      inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hζ)
    have hF := G.anchoredForm_rotG hζ (0 : Fin n → Fin H → ℂ) (0 : Fin m → Fin H → ℂ)
      (p := (x, t)) ht
    rw [smul_zero, smul_zero] at hF
    have hl : (Grassmann.coeff K ∘ₗ fibreMap n m H T) (G.anchoredForm 0 0 (rotG ζ (x, t)))
        = ((starRingEnd ℂ) ζ ^ (H * m) * ζ ^ (H * n))
          * (Grassmann.coeff K ∘ₗ fibreMap n m H T) (G.anchoredForm 0 0 (x, t)) := by
      rw [hF, LinearMap.comp_apply, LinearMap.comp_apply, map_smul, fibreMap_rot, hinv,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [hWf]
    simp only
    rw [G.zFactor_rotG, hl, pow_add]
    ring
  have hval : ∀ lam : Fin n → Fin H → ℂ, Grassmann.coeff K (G.omegaD T lam 0 q t)
      = ∫ x : Fin n → Space H T, Wf (x, t)
          * exp (lamDot lam ((x, t) : GraphSpace n m H T)) := by
    intro lam
    rw [G.coeff_omegaD, hWf]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hz : G.zDot (0 : Fin m → Fin H → ℂ) ((x, t) : GraphSpace n m H T) = 0 := by
      simp [Graph.zDot]
    simp only [LinearMap.comp_apply]
    rw [G.anchoredForm_eq_exp_smul lam 0, hz, sub_zero, map_smul, map_smul, smul_eq_mul]
    ring
  by_cases hN : H * n ≤ k + H * m
  · obtain ⟨P, hP, heval⟩ := lamDot_moment_polynomial hW ht (k + H * m - H * n)
    refine ⟨P, hP, fun lam => ?_⟩
    rw [hval lam, ← heval lam]
    have hsum := hasSum_lamDot_series hW lam ht
    have hsingle := hasSum_single (k + H * m - H * n)
      (f := fun j : ℕ => ∫ x : Fin n → Space H T, Wf (x, t)
        * (lamDot lam ((x, t) : GraphSpace n m H T) ^ j / (j.factorial : ℂ)))
      (fun j hj => lamDot_moment_eq_zero (k + H * m) (H * n) hrot lam (by omega))
    exact hsum.unique hsingle
  · refine ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, fun lam => ?_⟩
    rw [hval lam, map_zero]
    have hsum := hasSum_lamDot_series hW lam ht
    have hzero : (fun j : ℕ => ∫ x : Fin n → Space H T, Wf (x, t)
        * (lamDot lam ((x, t) : GraphSpace n m H T) ^ j / (j.factorial : ℂ)))
        = fun _ => 0 :=
      funext fun j => lamDot_moment_eq_zero (k + H * m) (H * n) hrot lam (by omega)
    rw [hzero] at hsum
    exact hsum.unique hasSum_zero

end HTProof
