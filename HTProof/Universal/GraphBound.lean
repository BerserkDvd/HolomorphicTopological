module

public import HTProof.Universal.GraphIntegral
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Gaussian bound of a connected graph

Layer U of `SPEC.md`. No field appears here. Towards statement U1.

For a connected graph on `n + 1` vertices with the last vertex at the origin, the positions of
the other vertices are bounded by their differences along the edges. Hence the quadratic form
`∑ₑ ‖x_e‖² / t_e` of the Schwinger times bounds `‖x‖²` from above, uniformly for times in a box.
This is what makes the integrals over the positions converge.
-/

@[expose] public section

namespace HTProof

variable {n m H T : ℕ}

/-- The positions of `n + 1` vertices from those of the first `n`: the last vertex is at the
origin. -/
noncomputable def anchorPos (n H T : ℕ) :
    (Fin n → Space H T) →L[ℝ] (Fin (n + 1) → Space H T) :=
  ContinuousLinearMap.pi fun v : Fin (n + 1) =>
    if h : (v : ℕ) < n then
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) ⟨v, h⟩
    else 0

theorem anchorPos_castSucc (x : Fin n → Space H T) (v : Fin n) :
    anchorPos n H T x (Fin.castSucc v) = x v := by
  simp [anchorPos]

theorem anchorPos_last (x : Fin n → Space H T) : anchorPos n H T x (Fin.last n) = 0 := by
  simp [anchorPos]

/-- The differences of the positions along the edges, with the last vertex at the origin. -/
noncomputable def Graph.anchoredDiff (G : Graph (n + 1) m) :
    (Fin n → Space H T) →L[ℝ] (Fin m → Space H T) :=
  ContinuousLinearMap.pi fun e =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Space H T) (G.src e)
      - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Space H T) (G.tgt e)).comp
    (anchorPos n H T)

theorem Graph.anchoredDiff_apply (G : Graph (n + 1) m) (x : Fin n → Space H T) (e : Fin m) :
    G.anchoredDiff x e = anchorPos n H T x (G.src e) - anchorPos n H T x (G.tgt e) := rfl

/-- The spacetime part of an anchored edge map is the difference along the edge. -/
theorem Graph.anchoredEdgeMap_fst (G : Graph (n + 1) m) (e : Fin m) (p : GraphSpace n m H T) :
    (G.anchoredEdgeMap e p).1 = G.anchoredDiff p.1 e := rfl

/-- For a connected graph, the positions are determined by their differences along the
edges. -/
theorem Graph.anchoredDiff_injective (G : Graph (n + 1) m) (hG : G.Connected) :
    Function.Injective (G.anchoredDiff (H := H) (T := T)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have he : ∀ e, anchorPos n H T x (G.src e) = anchorPos n H T x (G.tgt e) := fun e =>
    sub_eq_zero.mp (congrFun hx e)
  have hadj : ∀ v w, G.Adj v w → anchorPos n H T x v = anchorPos n H T x w := by
    rintro v w ⟨e, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact he e
    · exact (he e).symm
  have hall : ∀ v w, Relation.ReflTransGen G.Adj v w →
      anchorPos n H T x v = anchorPos n H T x w := by
    intro v w h
    induction h with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hadj _ _ hbc)
  funext v
  have h := hall (Fin.castSucc v) (Fin.last n) (hG _ _)
  rw [anchorPos_last, anchorPos_castSucc] at h
  exact h

/-- For a connected graph, the positions are bounded by their differences along the edges. -/
theorem Graph.exists_norm_le (G : Graph (n + 1) m) (hG : G.Connected) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Fin n → Space H T, ‖x‖ ≤ K * ‖G.anchoredDiff x‖ := by
  have hker : LinearMap.ker (G.anchoredDiff (H := H) (T := T)).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (G.anchoredDiff_injective hG)
  obtain ⟨K, hK, hanti⟩ :=
    (G.anchoredDiff (H := H) (T := T)).toLinearMap.exists_antilipschitzWith hker
  refine ⟨K, by exact_mod_cast hK, fun x => ?_⟩
  exact (G.anchoredDiff (H := H) (T := T)).bound_of_antilipschitz hanti x

/-- The Gaussian bound of a connected graph: for Schwinger times in `(0, M]`, the quadratic
form `∑ₑ ‖x_e‖² / t_e` bounds `‖x‖²`, with a constant which depends on the graph only. -/
theorem Graph.exists_quadratic_bound (G : Graph (n + 1) m) (hG : G.Connected) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℝ) (t : Fin m → ℝ), 0 < M → (∀ e, 0 < t e ∧ t e ≤ M) →
      ∀ x : Fin n → Space H T,
        ‖x‖ ^ 2 ≤ K ^ 2 * M * ∑ e, ‖G.anchoredDiff x e‖ ^ 2 / t e := by
  obtain ⟨K, hK, hbound⟩ := G.exists_norm_le (H := H) (T := T) hG
  refine ⟨K, hK, fun M t hM ht x => ?_⟩
  set S : ℝ := ∑ e, ‖G.anchoredDiff x e‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => sq_nonneg _
  -- the sup norm of the differences is at most the square root of the sum of squares
  have hD : ‖G.anchoredDiff x‖ ^ 2 ≤ S := by
    have h1 : ‖G.anchoredDiff x‖ ≤ Real.sqrt S := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro e
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum (f := fun e => ‖G.anchoredDiff x e‖ ^ 2)
        (fun e _ => sq_nonneg _) (Finset.mem_univ e)
    calc ‖G.anchoredDiff x‖ ^ 2 ≤ Real.sqrt S ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = S := Real.sq_sqrt hS0
  -- each term is at most `M` times the term divided by the time
  have hT : S ≤ M * ∑ e, ‖G.anchoredDiff x e‖ ^ 2 / t e := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have hte := ht e
    have ha : 0 ≤ ‖G.anchoredDiff x e‖ ^ 2 := sq_nonneg _
    rw [mul_div_assoc', le_div_iff₀ hte.1]
    nlinarith [hte.2]
  calc ‖x‖ ^ 2 ≤ (K * ‖G.anchoredDiff x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2
    _ = K ^ 2 * ‖G.anchoredDiff x‖ ^ 2 := by ring
    _ ≤ K ^ 2 * S := by gcongr
    _ ≤ K ^ 2 * (M * ∑ e, ‖G.anchoredDiff x e‖ ^ 2 / t e) := by gcongr
    _ = K ^ 2 * M * ∑ e, ‖G.anchoredDiff x e‖ ^ 2 / t e := by ring

/-- The square of the norm of a point of spacetime is at most the sum of the squares of its
coordinates. -/
theorem Space.norm_sq_le (x : Space H T) :
    ‖x‖ ^ 2 ≤ ∑ a, ‖x.1 a‖ ^ 2 + ∑ b, ‖x.2 b‖ ^ 2 := by
  have h1 : ‖x.1‖ ^ 2 ≤ ∑ a, ‖x.1 a‖ ^ 2 := by
    have hS0 : 0 ≤ ∑ a, ‖x.1 a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have h : ‖x.1‖ ≤ Real.sqrt (∑ a, ‖x.1 a‖ ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro a
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun a => ‖x.1 a‖ ^ 2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ a))
    calc ‖x.1‖ ^ 2 ≤ Real.sqrt (∑ a, ‖x.1 a‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ∑ a, ‖x.1 a‖ ^ 2 := Real.sq_sqrt hS0
  have h2 : ‖x.2‖ ^ 2 ≤ ∑ b, ‖x.2 b‖ ^ 2 := by
    have hS0 : 0 ≤ ∑ b, ‖x.2 b‖ ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
    have h : ‖x.2‖ ≤ Real.sqrt (∑ b, ‖x.2 b‖ ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro b
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun b => ‖x.2 b‖ ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ b))
    calc ‖x.2‖ ^ 2 ≤ Real.sqrt (∑ b, ‖x.2 b‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ∑ b, ‖x.2 b‖ ^ 2 := Real.sq_sqrt hS0
  have h3 : 0 ≤ ∑ a, ‖x.1 a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h4 : 0 ≤ ∑ b, ‖x.2 b‖ ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

open Complex in
/-- The modulus of the shifted weight of the mixed propagator: a Gaussian in the position, up
to a linear term from the shift. -/
theorem norm_weightAt_le (z : Fin H → ℂ) {q : SpaceTime H T} (hq : 0 < q.2) :
    ‖weightAt z q‖ ≤ Real.exp (-(‖q.1‖ ^ 2 / q.2) + (∑ a, ‖z a‖) * ‖q.1‖ / q.2) := by
  have hπ : Real.pi ^ (-(T : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
      (by have : (0 : ℝ) ≤ T := Nat.cast_nonneg T; linarith)
  have hπ0 : 0 ≤ Real.pi ^ (-(T : ℝ) / 2) := Real.rpow_nonneg Real.pi_pos.le _
  -- real parts of the two kinds of terms
  have hs : ∀ b : Fin T, (sCoord b q ^ 2).re = ‖q.1.2 b‖ ^ 2 / q.2 := by
    intro b
    simp only [sCoord]
    rw [← Complex.ofReal_pow, Complex.ofReal_re, div_pow, Real.sq_sqrt hq.le, Real.norm_eq_abs,
      sq_abs]
  have hy : ∀ a : Fin H, ‖q.1.1 a‖ ^ 2 / q.2 - ‖z a‖ * ‖q.1‖ / q.2
      ≤ ((q.1.1 a + z a) * yCoord a q).re := by
    intro a
    have h1 : ((q.1.1 a + z a) * yCoord a q).re
        = (‖q.1.1 a‖ ^ 2 + (z a * (starRingEnd ℂ) (q.1.1 a)).re) / q.2 := by
      simp only [yCoord]
      rw [mul_div_assoc', Complex.div_ofReal_re, add_mul, Complex.add_re, Complex.mul_conj,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h2 : -(‖z a‖ * ‖q.1‖) ≤ (z a * (starRingEnd ℂ) (q.1.1 a)).re := by
      have h3 : |(z a * (starRingEnd ℂ) (q.1.1 a)).re| ≤ ‖z a‖ * ‖q.1.1 a‖ := by
        calc |(z a * (starRingEnd ℂ) (q.1.1 a)).re| ≤ ‖z a * (starRingEnd ℂ) (q.1.1 a)‖ :=
              Complex.abs_re_le_norm _
          _ = ‖z a‖ * ‖q.1.1 a‖ := by rw [norm_mul, RCLike.norm_conj]
      have h4 : ‖q.1.1 a‖ ≤ ‖q.1‖ := (norm_le_pi_norm q.1.1 a).trans (norm_fst_le q.1)
      have h5 : ‖z a‖ * ‖q.1.1 a‖ ≤ ‖z a‖ * ‖q.1‖ :=
        mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      linarith [neg_abs_le (z a * (starRingEnd ℂ) (q.1.1 a)).re]
    rw [h1, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hq.le
  -- the modulus
  have hnorm : ‖weightAt z q‖ = Real.pi ^ (-(T : ℝ) / 2)
      * Real.exp ((-(∑ b, sCoord b q ^ 2) - ∑ a, (q.1.1 a + z a) * yCoord a q).re) := by
    simp only [weightAt]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hπ0, Complex.norm_exp]
  rw [hnorm]
  have hre : (-(∑ b, sCoord b q ^ 2) - ∑ a, (q.1.1 a + z a) * yCoord a q).re
      ≤ -(‖q.1‖ ^ 2 / q.2) + (∑ a, ‖z a‖) * ‖q.1‖ / q.2 := by
    rw [Complex.sub_re, Complex.neg_re, Complex.re_sum, Complex.re_sum]
    simp only [hs]
    have hsum : ∑ a, (‖q.1.1 a‖ ^ 2 / q.2 - ‖z a‖ * ‖q.1‖ / q.2)
        ≤ ∑ a, ((q.1.1 a + z a) * yCoord a q).re := Finset.sum_le_sum fun a _ => hy a
    have hsq := Space.norm_sq_le q.1
    have hdiv : ‖q.1‖ ^ 2 / q.2
        ≤ (∑ a, ‖q.1.1 a‖ ^ 2 + ∑ b, ‖q.1.2 b‖ ^ 2) / q.2 :=
      div_le_div_of_nonneg_right hsq hq.le
    have e1 : ∑ a, (‖q.1.1 a‖ ^ 2 / q.2 - ‖z a‖ * ‖q.1‖ / q.2)
        = (∑ a, ‖q.1.1 a‖ ^ 2) / q.2 - (∑ a, ‖z a‖) * ‖q.1‖ / q.2 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_mul]
    have e2 : ∑ b, ‖q.1.2 b‖ ^ 2 / q.2 = (∑ b, ‖q.1.2 b‖ ^ 2) / q.2 := by
      rw [Finset.sum_div]
    rw [e1] at hsum
    rw [e2]
    rw [add_div] at hdiv
    linarith
  calc Real.pi ^ (-(T : ℝ) / 2)
        * Real.exp ((-(∑ b, sCoord b q ^ 2) - ∑ a, (q.1.1 a + z a) * yCoord a q).re)
      ≤ 1 * Real.exp ((-(∑ b, sCoord b q ^ 2) - ∑ a, (q.1.1 a + z a) * yCoord a q).re) :=
        mul_le_mul_of_nonneg_right hπ (Real.exp_pos _).le
    _ = Real.exp ((-(∑ b, sCoord b q ^ 2) - ∑ a, (q.1.1 a + z a) * yCoord a q).re) := one_mul _
    _ ≤ Real.exp (-(‖q.1‖ ^ 2 / q.2) + (∑ a, ‖z a‖) * ‖q.1‖ / q.2) := Real.exp_le_exp.mpr hre

/-- The modulus of the plane wave grows at most exponentially in the positions. -/
theorem norm_planeWave_le (lam : Fin n → Fin H → ℂ) (p : GraphSpace n m H T) :
    ‖planeWave lam p‖ ≤ Real.exp ((∑ v, ∑ a, ‖lam v a‖) * ‖p.1‖) := by
  simp only [planeWave]
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  rw [Complex.re_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Complex.re_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  calc (lam v a * (p.1 v).1 a).re ≤ ‖lam v a * (p.1 v).1 a‖ := Complex.re_le_norm _
    _ = ‖lam v a‖ * ‖(p.1 v).1 a‖ := norm_mul _ _
    _ ≤ ‖lam v a‖ * ‖p.1‖ :=
        mul_le_mul_of_nonneg_left
          (((norm_le_pi_norm (p.1 v).1 a).trans (norm_fst_le (p.1 v))).trans
            (norm_le_pi_norm p.1 v)) (norm_nonneg _)

/-- The weight of the graph integrand with the last vertex at the origin: the plane wave times
the product of the weights of the edges. -/
noncomputable def Graph.anchoredWeight (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (p : GraphSpace n m H T) : ℂ :=
  planeWave lam p * ∏ e, weightAt (z e) (G.anchoredEdgeMap e p)

/-- The Gaussian bound for the weight of the integrand of a connected graph: for Schwinger
times in `[δ, M]`, its modulus is at most `exp(B ‖x‖ - c ‖x‖²)` with `c > 0`. -/
theorem Graph.exists_weight_bound (G : Graph (n + 1) m) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) :
    ∃ B c : ℝ, 0 < c ∧ ∀ p : GraphSpace n m H T, (∀ e, δ ≤ p.2 e ∧ p.2 e ≤ M) →
      ‖G.anchoredWeight lam z p‖ ≤ Real.exp (B * ‖p.1‖ - c * ‖p.1‖ ^ 2) := by
  obtain ⟨K, hK, hquad⟩ := G.exists_quadratic_bound (H := H) (T := T) hG
  set Λ : ℝ := ∑ v, ∑ a, ‖lam v a‖ with hΛ
  set Z : Fin m → ℝ := fun e => ∑ a, ‖z e a‖ with hZ
  set Dn : ℝ := ‖G.anchoredDiff (H := H) (T := T)‖ with hDn
  have hZ0 : ∀ e, 0 ≤ Z e := fun e => Finset.sum_nonneg fun a _ => norm_nonneg _
  refine ⟨Λ + (∑ e, Z e) * Dn / δ, 1 / (K ^ 2 * M), by positivity, fun p hp => ?_⟩
  have hpos : ∀ e, 0 < p.2 e := fun e => lt_of_lt_of_le hδ (hp e).1
  -- the factors
  have hedge : ∀ e, ‖weightAt (z e) (G.anchoredEdgeMap e p)‖
      ≤ Real.exp (-(‖G.anchoredDiff p.1 e‖ ^ 2 / p.2 e)
          + Z e * ‖G.anchoredDiff p.1 e‖ / p.2 e) := fun e =>
    norm_weightAt_le (z e) (q := G.anchoredEdgeMap e p) (hpos e)
  have hprod : ‖G.anchoredWeight lam z p‖
      ≤ Real.exp (Λ * ‖p.1‖
          + ∑ e, (-(‖G.anchoredDiff p.1 e‖ ^ 2 / p.2 e)
              + Z e * ‖G.anchoredDiff p.1 e‖ / p.2 e)) := by
    simp only [Graph.anchoredWeight]
    rw [norm_mul, norm_prod, Real.exp_add, Real.exp_sum]
    exact mul_le_mul (norm_planeWave_le lam p)
      (Finset.prod_le_prod₀ (fun e _ => norm_nonneg _) fun e _ => hedge e)
      (Finset.prod_nonneg fun e _ => norm_nonneg _) (Real.exp_pos _).le
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  -- the linear terms
  have hlin : ∑ e, Z e * ‖G.anchoredDiff p.1 e‖ / p.2 e ≤ (∑ e, Z e) * Dn / δ * ‖p.1‖ := by
    have hterm : ∀ e, Z e * ‖G.anchoredDiff p.1 e‖ / p.2 e ≤ Z e * (Dn * ‖p.1‖) / δ := by
      intro e
      have h1 : ‖G.anchoredDiff p.1 e‖ ≤ Dn * ‖p.1‖ :=
        (norm_le_pi_norm (G.anchoredDiff p.1) e).trans
          ((G.anchoredDiff (H := H) (T := T)).le_opNorm p.1)
      have h2 : 0 ≤ Z e * (Dn * ‖p.1‖) :=
        mul_nonneg (hZ0 e) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      calc Z e * ‖G.anchoredDiff p.1 e‖ / p.2 e
          ≤ Z e * (Dn * ‖p.1‖) / p.2 e :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (hZ0 e)) (hpos e).le
        _ ≤ Z e * (Dn * ‖p.1‖) / δ := div_le_div_of_nonneg_left h2 hδ (hp e).1
    calc ∑ e, Z e * ‖G.anchoredDiff p.1 e‖ / p.2 e
        ≤ ∑ e, Z e * (Dn * ‖p.1‖) / δ := Finset.sum_le_sum fun e _ => hterm e
      _ = (∑ e, Z e) * Dn / δ * ‖p.1‖ := by
          rw [← Finset.sum_div, ← Finset.sum_mul]
          ring
  -- the quadratic terms
  have hq := hquad M p.2 hM (fun e => ⟨hpos e, (hp e).2⟩) p.1
  have hK2 : 0 < K ^ 2 * M := by positivity
  have hquad' : 1 / (K ^ 2 * M) * ‖p.1‖ ^ 2 ≤ ∑ e, ‖G.anchoredDiff p.1 e‖ ^ 2 / p.2 e := by
    rw [one_div, inv_mul_le_iff₀ hK2]
    exact hq
  have hsplit : ∑ e, (-(‖G.anchoredDiff p.1 e‖ ^ 2 / p.2 e)
        + Z e * ‖G.anchoredDiff p.1 e‖ / p.2 e)
      = -(∑ e, ‖G.anchoredDiff p.1 e‖ ^ 2 / p.2 e)
        + ∑ e, Z e * ‖G.anchoredDiff p.1 e‖ / p.2 e := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hsplit]
  linarith

/-- The differences of the positions along the edges. -/
noncomputable def Graph.diff (G : Graph n m) :
    (Fin n → Space H T) →L[ℝ] (Fin m → Space H T) :=
  ContinuousLinearMap.pi fun e =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) (G.src e)
      - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) (G.tgt e)

theorem Graph.diff_apply (G : Graph n m) (x : Fin n → Space H T) (e : Fin m) :
    G.diff x e = x (G.src e) - x (G.tgt e) := rfl

/-- The edge map is the difference along the edge and its Schwinger time. -/
theorem Graph.edgeMap_eq (G : Graph n m) (e : Fin m) (p : GraphSpace n m H T) :
    G.edgeMap e p = (G.diff p.1 e, p.2 e) := rfl

/-- For a connected graph, positions with vanishing differences along the edges are all
equal. -/
theorem Graph.eq_of_diff_eq_zero (G : Graph n m) (hG : G.Connected) {x : Fin n → Space H T}
    (hx : G.diff x = 0) (v w : Fin n) : x v = x w := by
  have he : ∀ e, x (G.src e) = x (G.tgt e) := fun e => sub_eq_zero.mp (congrFun hx e)
  have hadj : ∀ v w, G.Adj v w → x v = x w := by
    rintro v w ⟨e, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact he e
    · exact (he e).symm
  have hall : ∀ v w, Relation.ReflTransGen G.Adj v w → x v = x w := by
    intro v w h
    induction h with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hadj _ _ hbc)
  exact hall v w (hG v w)

/-- For a connected graph, the positions are bounded by their differences along the edges and
the position of one vertex. -/
theorem Graph.exists_norm_le_diff (G : Graph n m) (hG : G.Connected) (v₀ : Fin n) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Fin n → Space H T, ‖x‖ ≤ K * (‖G.diff x‖ + ‖x v₀‖) := by
  set Ψ : (Fin n → Space H T) →L[ℝ] (Fin m → Space H T) × Space H T :=
    (G.diff (H := H) (T := T)).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) v₀) with hΨ
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : G.diff x = 0 := congrArg Prod.fst hx
    have h2 : x v₀ = 0 := congrArg Prod.snd hx
    funext v
    rw [G.eq_of_diff_eq_zero hG h1 v v₀, h2]
    rfl
  have hker : LinearMap.ker Ψ.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨K, hK, hanti⟩ := Ψ.toLinearMap.exists_antilipschitzWith hker
  refine ⟨K, by exact_mod_cast hK, fun x => ?_⟩
  have h := Ψ.bound_of_antilipschitz hanti x
  have hmax : ‖Ψ x‖ ≤ ‖G.diff x‖ + ‖x v₀‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact h.trans (mul_le_mul_of_nonneg_left hmax K.coe_nonneg)

/-- A Gaussian bound for the product of the weights along a family of differences `Δ`: on a
region where the positions are bounded by their differences up to a constant `R`, and for
Schwinger times in `[δ, M]`, the modulus is at most `C exp(B ‖x‖ - c ‖x‖²)` with `c > 0`. -/
theorem exists_prod_weightAt_bound (Δ : (Fin n → Space H T) →L[ℝ] (Fin m → Space H T))
    (Rg : Set (Fin n → Space H T)) {K R : ℝ} (hK : 0 < K)
    (hΔ : ∀ x ∈ Rg, ‖x‖ ≤ K * (‖Δ x‖ + R)) (z : Fin m → Fin H → ℂ) {δ M : ℝ} (hδ : 0 < δ)
    (hM : 0 < M) :
    ∃ B c C : ℝ, 0 < c ∧ ∀ x ∈ Rg, ∀ t : Fin m → ℝ, (∀ e, δ ≤ t e ∧ t e ≤ M) →
      ‖∏ e, weightAt (z e) ((Δ x e, t e) : SpaceTime H T)‖
        ≤ C * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) := by
  set Z : Fin m → ℝ := fun e => ∑ a, ‖z e a‖ with hZ
  have hZ0 : ∀ e, 0 ≤ Z e := fun e => Finset.sum_nonneg fun a _ => norm_nonneg _
  refine ⟨(∑ e, Z e) * ‖Δ‖ / δ, 1 / (2 * K ^ 2 * M), Real.exp (R ^ 2 / M), by positivity,
    fun x hx t ht => ?_⟩
  have hpos : ∀ e, 0 < t e := fun e => lt_of_lt_of_le hδ (ht e).1
  have hedge : ∀ e, ‖weightAt (z e) ((Δ x e, t e) : SpaceTime H T)‖
      ≤ Real.exp (-(‖Δ x e‖ ^ 2 / t e) + Z e * ‖Δ x e‖ / t e) := fun e =>
    norm_weightAt_le (z e) (q := (Δ x e, t e)) (hpos e)
  have hprod : ‖∏ e, weightAt (z e) ((Δ x e, t e) : SpaceTime H T)‖
      ≤ Real.exp (∑ e, (-(‖Δ x e‖ ^ 2 / t e) + Z e * ‖Δ x e‖ / t e)) := by
    rw [norm_prod, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun e _ => norm_nonneg _) fun e _ => hedge e
  -- the linear terms
  have hlin : ∑ e, Z e * ‖Δ x e‖ / t e ≤ (∑ e, Z e) * ‖Δ‖ / δ * ‖x‖ := by
    have hterm : ∀ e, Z e * ‖Δ x e‖ / t e ≤ Z e * (‖Δ‖ * ‖x‖) / δ := by
      intro e
      have h1 : ‖Δ x e‖ ≤ ‖Δ‖ * ‖x‖ := (norm_le_pi_norm (Δ x) e).trans (Δ.le_opNorm x)
      have h2 : 0 ≤ Z e * (‖Δ‖ * ‖x‖) :=
        mul_nonneg (hZ0 e) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      calc Z e * ‖Δ x e‖ / t e ≤ Z e * (‖Δ‖ * ‖x‖) / t e :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (hZ0 e)) (hpos e).le
        _ ≤ Z e * (‖Δ‖ * ‖x‖) / δ := div_le_div_of_nonneg_left h2 hδ (ht e).1
    calc ∑ e, Z e * ‖Δ x e‖ / t e ≤ ∑ e, Z e * (‖Δ‖ * ‖x‖) / δ :=
          Finset.sum_le_sum fun e _ => hterm e
      _ = (∑ e, Z e) * ‖Δ‖ / δ * ‖x‖ := by
          rw [← Finset.sum_div, ← Finset.sum_mul]
          ring
  -- the quadratic terms
  set S : ℝ := ∑ e, ‖Δ x e‖ ^ 2 with hS
  set Q : ℝ := ∑ e, ‖Δ x e‖ ^ 2 / t e with hQ
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => sq_nonneg _
  have hD : ‖Δ x‖ ^ 2 ≤ S := by
    have h1 : ‖Δ x‖ ≤ Real.sqrt S := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro e
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun e => ‖Δ x e‖ ^ 2)
        (fun e _ => sq_nonneg _) (Finset.mem_univ e))
    calc ‖Δ x‖ ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = S := Real.sq_sqrt hS0
  have hT : S ≤ M * Q := by
    rw [hS, hQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have hte := ht e
    have ha : 0 ≤ ‖Δ x e‖ ^ 2 := sq_nonneg _
    rw [mul_div_assoc', le_div_iff₀ (hpos e)]
    nlinarith [hte.2]
  have hx2 : ‖x‖ ^ 2 ≤ 2 * K ^ 2 * (‖Δ x‖ ^ 2 + R ^ 2) := by
    have hsq : ‖x‖ ^ 2 ≤ (K * (‖Δ x‖ + R)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) (hΔ x hx) 2
    nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg (‖Δ x‖ - R))]
  have hK2 : 0 < 2 * K ^ 2 * M := by positivity
  have hc : 1 / (2 * K ^ 2 * M) * ‖x‖ ^ 2 ≤ Q + R ^ 2 / M := by
    rw [one_div, inv_mul_le_iff₀ hK2]
    calc ‖x‖ ^ 2 ≤ 2 * K ^ 2 * (‖Δ x‖ ^ 2 + R ^ 2) := hx2
      _ ≤ 2 * K ^ 2 * (M * Q + R ^ 2) := by gcongr; exact hD.trans hT
      _ = 2 * K ^ 2 * M * (Q + R ^ 2 / M) := by field_simp
  have hsplit : ∑ e, (-(‖Δ x e‖ ^ 2 / t e) + Z e * ‖Δ x e‖ / t e)
      = -Q + ∑ e, Z e * ‖Δ x e‖ / t e := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  refine hprod.trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [hsplit]
  linarith

end HTProof
