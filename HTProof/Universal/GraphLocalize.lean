module

public import HTProof.Universal.GraphKirchhoff
public import HTProof.Universal.GraphDegree

/-!
# The functions `y` along the edges under the integral

Layer U of `SPEC.md`, section 3.3; a step towards statement U6. No field appears here.

`Graph.integral_localize`: let `x₀` solve Kirchhoff's equations for the momenta `λ`, with
currents `ŷ_e^a = y^a` along `e` at `x₀`. For a finite family `S` of pairs `(e, a)`, with
repetitions allowed, and a function `P` of the topological coordinates only,

`∫ (∏_S y_e^a) P · W(λ, z) = exp(-z · ŷ) (∏_S ŷ_e^a) ∫ P · W(0, 0)`,

where `W(λ, z)` is the weight of the graph integrand. So under the integral each `y_e^a` is the
current through the edge.

The proof translates the positions by `x₀`, which removes the momenta and replaces `y` by
`y + ŷ`. What is left is an antiholomorphic expression times a weight which is invariant under
rotations of the holomorphic coordinates, and only its part of degree zero in `y` survives.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The holomorphic coordinate along an edge, in terms of the incidences. -/
theorem Graph.anchoredEdgeMap_hol_eq_sum (G : Graph (n + 1) m) (e : Fin m) (a : Fin H)
    (x : Fin n → Space H T) (t : Fin m → ℝ) :
    (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T)).1.1 a
      = ∑ w, (G.incidence e w : ℂ) * (x w).1 a := by
  rw [G.anchoredEdgeMap_fst, G.anchoredDiff_eq_sum]
  simp [Prod.fst_sum, Finset.sum_apply]

/-- The holomorphic coordinate along an edge is additive in the positions. -/
theorem Graph.anchoredEdgeMap_hol_add (G : Graph (n + 1) m) (e : Fin m) (a : Fin H)
    (x x' : Fin n → Space H T) (t : Fin m → ℝ) :
    (G.anchoredEdgeMap e ((x + x', t) : GraphSpace n m H T)).1.1 a
      = (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T)).1.1 a
        + (G.anchoredEdgeMap e ((x', t) : GraphSpace n m H T)).1.1 a := by
  simp only [G.anchoredEdgeMap_hol_eq_sum, Pi.add_apply, Prod.fst_add, mul_add,
    Finset.sum_add_distrib]

/-- The function `y^a` along an edge is additive in the positions. -/
theorem Graph.yCoord_anchored_add (G : Graph (n + 1) m) (e : Fin m) (a : Fin H)
    (x x' : Fin n → Space H T) (t : Fin m → ℝ) :
    yCoord a (G.anchoredEdgeMap e ((x + x', t) : GraphSpace n m H T))
      = yCoord a (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T))
        + yCoord a (G.anchoredEdgeMap e ((x', t) : GraphSpace n m H T)) := by
  simp only [G.yCoord_anchored, Pi.add_apply, Prod.fst_add, mul_add, Finset.sum_add_distrib,
    map_add, add_div]

/-- The function `s^b` along an edge does not change under a translation of the holomorphic
coordinates. -/
theorem Graph.sCoord_anchored_add (G : Graph (n + 1) m) (e : Fin m) (b : Fin T)
    (x x' : Fin n → Space H T) (t : Fin m → ℝ) (hx' : ∀ v, (x' v).2 = 0) :
    sCoord b (G.anchoredEdgeMap e ((x + x', t) : GraphSpace n m H T))
      = sCoord b (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T)) := by
  have h : (G.anchoredEdgeMap e ((x + x', t) : GraphSpace n m H T)).1.2 b
      = (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T)).1.2 b := by
    rw [G.anchoredEdgeMap_fst, G.anchoredEdgeMap_fst, G.anchoredDiff_eq_sum,
      G.anchoredDiff_eq_sum]
    simp [Prod.snd_sum, Finset.sum_apply, hx']
  simp only [sCoord]
  rw [h]
  rfl

/-- Kirchhoff's equations, paired with the holomorphic coordinates along the edges. -/
theorem Graph.sum_hol_mul_yCoord_kirchhoff (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    {t : Fin m → ℝ} (x₀ : Fin n → Space H T)
    (hk : ∀ v a, G.shiftFun v a ((x₀, t) : GraphSpace n m H T) = lam v a)
    (x : Fin n → Space H T) :
    ∑ e, ∑ a, (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T)).1.1 a
        * yCoord a (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T))
      = lamDot lam ((x, t) : GraphSpace n m H T) := by
  calc ∑ e, ∑ a, (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T)).1.1 a
          * yCoord a (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T))
      = ∑ e, ∑ a, ∑ w, (x w).1 a * ((G.incidence e w : ℂ)
          * yCoord a (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T))) := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
        rw [G.anchoredEdgeMap_hol_eq_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ a, ∑ e, ∑ w, (x w).1 a * ((G.incidence e w : ℂ)
          * yCoord a (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T))) := Finset.sum_comm
    _ = ∑ a, ∑ w, ∑ e, (x w).1 a * ((G.incidence e w : ℂ)
          * yCoord a (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T))) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ w, lam w a * (x w).1 a := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.mul_sum, ← hk w a, Graph.shiftFun, mul_comm]
    _ = lamDot lam ((x, t) : GraphSpace n m H T) := Finset.sum_comm

/-- The weight of the graph integrand after a translation by a solution `x₀` of Kirchhoff's
equations: the momenta disappear, the shifts move by the holomorphic coordinates of `x₀` along
the edges, and a constant factor appears. -/
theorem Graph.anchoredWeight_translate (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (x₀ : Fin n → Space H T)
    (hx₀ : ∀ v, (x₀ v).2 = 0)
    (hk : ∀ v a, G.shiftFun v a ((x₀, t) : GraphSpace n m H T) = lam v a)
    (x : Fin n → Space H T) :
    G.anchoredWeight lam z ((x + x₀, t) : GraphSpace n m H T)
      = exp (-G.zDot z ((x₀, t) : GraphSpace n m H T))
        * G.anchoredWeight 0
            (fun e a => z e a + (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T)).1.1 a)
            ((x, t) : GraphSpace n m H T) := by
  have hexp : G.anchoredExponent lam z ((x + x₀, t) : GraphSpace n m H T)
      = -G.zDot z ((x₀, t) : GraphSpace n m H T)
        + G.anchoredExponent 0
            (fun e a => z e a + (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T)).1.1 a)
            ((x, t) : GraphSpace n m H T) := by
    have hlam : (∑ v, ∑ a, lam v a * (((x + x₀, t) : GraphSpace n m H T).1 v).1 a)
        = lamDot lam ((x, t) : GraphSpace n m H T)
          + lamDot lam ((x₀, t) : GraphSpace n m H T) := by
      simp only [lamDot, Pi.add_apply, Prod.fst_add, mul_add, Finset.sum_add_distrib]
    have hzero : (∑ v, ∑ a, (0 : Fin n → Fin H → ℂ) v a
        * (((x, t) : GraphSpace n m H T).1 v).1 a) = 0 := by simp
    have hsplit : ∀ e, ∑ a, ((G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T)).1.1 a
          + (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T)).1.1 a + z e a)
          * (yCoord a (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T))
            + yCoord a (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T)))
        = ∑ a, ((G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T)).1.1 a
              + (z e a + (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T)).1.1 a))
              * yCoord a (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T))
          + ∑ a, (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T)).1.1 a
              * yCoord a (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T))
          + ∑ a, (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T)).1.1 a
              * yCoord a (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T))
          + ∑ a, z e a * yCoord a (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T)) :=
      fun e => by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
    have hk1 := G.sum_hol_mul_yCoord_kirchhoff lam x₀ hk x
    have hk2 := G.sum_hol_mul_yCoord_kirchhoff lam x₀ hk x₀
    simp only [Graph.anchoredExponent, exponentSum, hlam, hzero, G.anchoredEdgeMap_hol_add,
      G.yCoord_anchored_add, G.sCoord_anchored_add _ _ x x₀ t hx₀, hsplit,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, hk1, hk2,
      Graph.zDot]
    ring
  rw [G.anchoredWeight_eq, G.anchoredWeight_eq, hexp, Complex.exp_add]
  ring

/-- The weight at `λ = z = 0` is invariant under the rotations of the holomorphic
coordinates. -/
theorem Graph.anchoredWeight_zero_rotG (G : Graph (n + 1) m) {ζ : ℂ}
    (hζ : ζ * (starRingEnd ℂ) ζ = 1) (p : GraphSpace n m H T) :
    G.anchoredWeight (0 : Fin n → Fin H → ℂ) 0 (rotG ζ p) = G.anchoredWeight 0 0 p := by
  have hpw : ∀ q : GraphSpace n m H T, planeWave (0 : Fin n → Fin H → ℂ) q = 1 := fun q => by
    simp [planeWave]
  have hedge : ∀ e, weightAt ((0 : Fin m → Fin H → ℂ) e) (G.anchoredEdgeMap e (rotG ζ p))
      = weightAt ((0 : Fin m → Fin H → ℂ) e) (G.anchoredEdgeMap e p) := fun e => by
    have h1 : G.anchoredEdgeMap e (rotG ζ p) = rotST ζ (G.anchoredEdgeMap e p) :=
      DFunLike.congr_fun (G.anchoredEdgeMap_comp_rotG e ζ) p
    rw [h1, weightAt_rotST hζ, Pi.zero_apply, smul_zero]
  simp only [Graph.anchoredWeight, hpw, hedge]

/-- Without momenta, the integral of a product of functions `y` along the edges times a
function which is invariant under the rotations of the holomorphic coordinates vanishes, unless
the product is empty; then the shifts do not matter. -/
theorem Graph.integral_yProd_zero_lam (G : Graph (n + 1) m) (hG : G.Connected)
    (z' : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    {κ : Type*} [DecidableEq κ] (S : Finset κ) (f : κ → Fin m × Fin H)
    (P : GraphSpace n m H T → ℂ) (hP1 : Poly1 (posTimes m) P)
    (hP2 : ∀ (ζ : ℂ) (p : GraphSpace n m H T), P (rotG ζ p) = P p) :
    ∫ x : Fin n → Space H T,
        (∏ i ∈ S, yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x, t) : GraphSpace n m H T)))
          * P (x, t) * G.anchoredWeight 0 z' (x, t)
      = if S = ∅ then ∫ x : Fin n → Space H T, P (x, t) * G.anchoredWeight 0 0 (x, t)
        else 0 := by
  classical
  -- the integrand at `z' = 0`
  obtain ⟨w, hw⟩ : ∃ w : GraphSpace n m H T → ℂ, w = fun p =>
      (∏ i ∈ S, yCoord (f i).2 (G.anchoredEdgeMap (f i).1 p)) * P p * G.anchoredWeight 0 0 p :=
    ⟨_, rfl⟩
  have hwG : Gauss1 (posTimes m) w := by
    have h := (G.gauss1_anchoredWeight (H := H) (T := T) hG 0 0).mul_poly1
      ((Poly1.finset_prod S (fun i p => yCoord (f i).2 (G.anchoredEdgeMap (f i).1 p)) fun i _ =>
        (poly2_yCoord (G.anchoredEdgeMap (f i).1) (f i).1 (fun _ => rfl) (f i).2).1).mul hP1)
    have hfun : w = fun p => G.anchoredWeight 0 0 p
        * ((∏ i ∈ S, yCoord (f i).2 (G.anchoredEdgeMap (f i).1 p)) * P p) := by
      rw [hw]
      funext p
      ring
    rw [hfun]
    exact h
  have hwc : Continuous fun x : Fin n → Space H T => w (x, t) :=
    continuous_fibre_of_differentiableAt fun x => hwG.1 x t ht
  have hαc : Continuous fun x : Fin n → Space H T =>
      -G.zDot z' ((x, t) : GraphSpace n m H T) :=
    (continuous_fibre_of_differentiableAt fun x => (G.poly1_zDot z').1 x t ht).neg
  obtain ⟨A, hA⟩ := G.norm_zDot_le (H := H) (T := T) z' ht
  have hint : Integrable (fun x : Fin n → Space H T => ‖w (x, t)‖
      * Real.exp (‖-G.zDot z' ((x, t) : GraphSpace n m H T)‖ + ‖(0 : ℂ)‖)) volume := by
    refine (hwG.integrable_norm_mul_exp (μ := volume) ht A).mono'
      (hwc.norm.mul (Real.continuous_exp.comp
        (hαc.norm.add continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le), norm_neg,
      norm_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hA x)) (norm_nonneg _)
  have hsum := hasSum_integral_exp_add volume (w := fun x : Fin n → Space H T => w (x, t))
    (α := fun x => -G.zDot z' ((x, t) : GraphSpace n m H T)) (β := fun _ => (0 : ℂ))
    hwc.aestronglyMeasurable hαc.aestronglyMeasurable
    (continuous_const : Continuous fun _ : Fin n → Space H T => (0 : ℂ)).aestronglyMeasurable
    hint
  -- the integral is the sum
  have hlhs : (fun x : Fin n → Space H T =>
        (∏ i ∈ S, yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x, t) : GraphSpace n m H T)))
          * P (x, t) * G.anchoredWeight 0 z' (x, t))
      = fun x => w (x, t) * exp (-G.zDot z' ((x, t) : GraphSpace n m H T) + 0) := by
    funext x
    have h0 : lamDot (0 : Fin n → Fin H → ℂ) ((x, t) : GraphSpace n m H T) = 0 := by
      simp [lamDot]
    rw [G.anchoredWeight_eq_zero_mul 0 z', h0, hw, add_zero, zero_sub]
    ring
  rw [hlhs]
  -- every term with positive antiholomorphic degree vanishes
  have hterm : ∀ jk : ℕ × ℕ, S.card + jk.1 + jk.2 ≠ 0 →
      ∫ x : Fin n → Space H T, w (x, t)
        * ((-G.zDot z' ((x, t) : GraphSpace n m H T)) ^ jk.1 / (jk.1.factorial : ℂ)
          * ((0 : ℂ) ^ jk.2 / (jk.2.factorial : ℂ))) = 0 := by
    rintro ⟨j, k⟩ hjk
    by_cases hk : k = 0
    · subst hk
      have hN : (0 : ℕ) ≠ S.card + j := by
        intro h
        exact hjk (by simpa using h.symm)
      obtain ⟨ζ, hζ, hpow⟩ := exists_unit_pow_eq_neg_one hN
      rw [pow_zero, one_mul] at hpow
      have hdet : |LinearMap.det ((rotPosEquiv (n := n) (H := H) (T := T) hζ :
          (Fin n → Space H T) ≃ₗ[ℝ] (Fin n → Space H T)) :
          (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T))| = 1 := abs_det_rotPos hζ
      obtain ⟨g, hg⟩ : ∃ g : (Fin n → Space H T) → ℂ, g = fun x => w (x, t)
          * ((-G.zDot z' ((x, t) : GraphSpace n m H T)) ^ j / (j.factorial : ℂ)
            * ((0 : ℂ) ^ 0 / ((0 : ℕ).factorial : ℂ))) := ⟨_, rfl⟩
      have hrot : ∀ x, g (rotPosEquiv hζ x) = (starRingEnd ℂ) ζ ^ (S.card + j) * g x := by
        intro x
        have hpt : ((rotPosEquiv hζ x, t) : GraphSpace n m H T) = rotG ζ (x, t) := rfl
        have hy : ∀ i : Fin m × Fin H, yCoord i.2 (G.anchoredEdgeMap i.1 (rotG ζ (x, t)))
            = (starRingEnd ℂ) ζ * yCoord i.2 (G.anchoredEdgeMap i.1 (x, t)) := fun i => by
          have h1 : G.anchoredEdgeMap i.1 (rotG ζ (x, t)) = rotST ζ (G.anchoredEdgeMap i.1 (x, t)) :=
            DFunLike.congr_fun (G.anchoredEdgeMap_comp_rotG i.1 ζ) (x, t)
          rw [h1, yCoord_rotST]
        have hneg : -((starRingEnd ℂ) ζ * G.zDot z' ((x, t) : GraphSpace n m H T))
            = (starRingEnd ℂ) ζ * -G.zDot z' ((x, t) : GraphSpace n m H T) := by ring
        rw [hg, hw]
        simp only [hpt, hy, hP2, G.anchoredWeight_zero_rotG hζ, G.zDot_rotG, hneg, mul_pow,
          Finset.prod_mul_distrib, Finset.prod_const, pow_add]
        ring
      have hI : ∫ x, g x = (starRingEnd ℂ) ζ ^ (S.card + j) * ∫ x, g x := by
        calc ∫ x, g x = ∫ x, g (rotPosEquiv hζ x) :=
              (HTProof.integral_comp_linearEquiv volume (rotPosEquiv hζ) hdet g).symm
          _ = ∫ x, (starRingEnd ℂ) ζ ^ (S.card + j) * g x := by simp only [hrot]
          _ = (starRingEnd ℂ) ζ ^ (S.card + j) * ∫ x, g x := integral_const_mul _ _
      rw [hpow] at hI
      have h2 : (2 : ℂ) * ∫ x, g x = 0 := by linear_combination hI
      have h3 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [hg] at h3
      exact h3
    · simp [zero_pow hk]
  by_cases hS : S = ∅
  · -- only the term `(0, 0)` remains
    simp only [hS, ↓reduceIte]
    have hsingle := hasSum_single (0, 0) (f := fun jk : ℕ × ℕ =>
      ∫ x : Fin n → Space H T, w (x, t)
        * ((-G.zDot z' ((x, t) : GraphSpace n m H T)) ^ jk.1 / (jk.1.factorial : ℂ)
          * ((0 : ℂ) ^ jk.2 / (jk.2.factorial : ℂ)))) (fun jk hjk => hterm jk (by
        intro h
        apply hjk
        have h1 : jk.1 = 0 := by omega
        have h2 : jk.2 = 0 := by omega
        exact Prod.ext h1 h2))
    rw [hsum.unique hsingle, hw, hS]
    simp
  · simp only [hS, ↓reduceIte]
    have hzero : (fun jk : ℕ × ℕ => ∫ x : Fin n → Space H T, w (x, t)
        * ((-G.zDot z' ((x, t) : GraphSpace n m H T)) ^ jk.1 / (jk.1.factorial : ℂ)
          * ((0 : ℂ) ^ jk.2 / (jk.2.factorial : ℂ)))) = fun _ => 0 := by
      funext jk
      refine hterm jk fun h => hS ?_
      have h1 : S.card = 0 := by omega
      exact Finset.card_eq_zero.mp h1
    rw [hzero] at hsum
    exact hsum.unique hasSum_zero

/-- **Under the integral each `y` along an edge is the Kirchhoff current.** Let `x₀` solve
Kirchhoff's equations for the momenta `λ`. For a finite set `S` of pairs of an edge and a
holomorphic direction, and a function `P` which is invariant under the rotations and the
translations of the holomorphic coordinates: the integral of `(∏_S y) P` against the weight
with momenta `λ` and shifts `z` is `exp(-z·ŷ) ∏_S ŷ` times the integral of `P` against the
weight without momenta and shifts, where `ŷ` are the functions `y` at `x₀`. -/
theorem Graph.integral_localize (G : Graph (n + 1) m) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (x₀ : Fin n → Space H T) (hx₀ : ∀ v, (x₀ v).2 = 0)
    (hk : ∀ v a, G.shiftFun v a ((x₀, t) : GraphSpace n m H T) = lam v a)
    {κ : Type*} [DecidableEq κ] (S : Finset κ) (f : κ → Fin m × Fin H)
    (P : GraphSpace n m H T → ℂ) (hP1 : Poly1 (posTimes m) P)
    (hP2 : ∀ (ζ : ℂ) (p : GraphSpace n m H T), P (rotG ζ p) = P p)
    (hP3 : ∀ (x x' : Fin n → Space H T) (t' : Fin m → ℝ), (∀ v, (x' v).2 = 0) →
      P (x + x', t') = P (x, t')) :
    ∫ x : Fin n → Space H T,
        (∏ i ∈ S, yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x, t) : GraphSpace n m H T)))
          * P (x, t) * G.anchoredWeight lam z (x, t)
      = exp (-G.zDot z ((x₀, t) : GraphSpace n m H T))
        * (∏ i ∈ S, yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x₀, t) : GraphSpace n m H T)))
        * ∫ x : Fin n → Space H T, P (x, t) * G.anchoredWeight 0 0 (x, t) := by
  classical
  obtain ⟨z', hz'⟩ : ∃ z' : Fin m → Fin H → ℂ, z' = fun e a =>
      z e a + (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T)).1.1 a := ⟨_, rfl⟩
  obtain ⟨yh, hyh⟩ : ∃ yh : Fin m × Fin H → ℂ, yh = fun i =>
      yCoord i.2 (G.anchoredEdgeMap i.1 ((x₀, t) : GraphSpace n m H T)) := ⟨_, rfl⟩
  have htrans : ∀ x : Fin n → Space H T,
      (∏ i ∈ S, yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x + x₀, t) : GraphSpace n m H T)))
          * P (x + x₀, t) * G.anchoredWeight lam z (x + x₀, t)
        = ∑ S' ∈ S.powerset, (exp (-G.zDot z ((x₀, t) : GraphSpace n m H T))
            * ∏ i ∈ S \ S', yh (f i))
          * ((∏ i ∈ S', yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x, t) : GraphSpace n m H T)))
            * P (x, t) * G.anchoredWeight 0 z' (x, t)) := by
    intro x
    have h1 : ∏ i ∈ S, yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x + x₀, t) : GraphSpace n m H T))
        = ∑ S' ∈ S.powerset,
          (∏ i ∈ S', yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x, t) : GraphSpace n m H T)))
            * ∏ i ∈ S \ S', yh (f i) := by
      simp only [G.yCoord_anchored_add, hyh]
      exact Finset.prod_add _ _ _
    rw [h1, hP3 x x₀ t hx₀, G.anchoredWeight_translate lam z x₀ hx₀ hk x, ← hz',
      Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S' _ => by ring
  have hint : ∀ S' ∈ S.powerset, Integrable (fun x : Fin n → Space H T =>
      (exp (-G.zDot z ((x₀, t) : GraphSpace n m H T)) * ∏ i ∈ S \ S', yh (f i))
        * ((∏ i ∈ S', yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x, t) : GraphSpace n m H T)))
          * P (x, t) * G.anchoredWeight 0 z' (x, t))) volume := by
    intro S' _
    have h := (G.gauss1_anchoredWeight (H := H) (T := T) hG 0 z').mul_poly1
      ((Poly1.finset_prod S' (fun i p => yCoord (f i).2 (G.anchoredEdgeMap (f i).1 p)) fun i _ =>
        (poly2_yCoord (G.anchoredEdgeMap (f i).1) (f i).1 (fun _ => rfl) (f i).2).1).mul hP1)
    have hi := (h.integrable_fibre (μ := volume) ht).const_mul
      (exp (-G.zDot z ((x₀, t) : GraphSpace n m H T)) * ∏ i ∈ S \ S', yh (f i))
    refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only
    ring
  calc ∫ x : Fin n → Space H T,
        (∏ i ∈ S, yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x, t) : GraphSpace n m H T)))
          * P (x, t) * G.anchoredWeight lam z (x, t)
      = ∫ x : Fin n → Space H T,
          (∏ i ∈ S, yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x + x₀, t) : GraphSpace n m H T)))
            * P (x + x₀, t) * G.anchoredWeight lam z (x + x₀, t) :=
        (integral_add_right_eq_self (μ := volume) (fun x : Fin n → Space H T =>
          (∏ i ∈ S, yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x, t) : GraphSpace n m H T)))
            * P (x, t) * G.anchoredWeight lam z (x, t)) x₀).symm
    _ = ∑ S' ∈ S.powerset, (exp (-G.zDot z ((x₀, t) : GraphSpace n m H T))
            * ∏ i ∈ S \ S', yh (f i))
          * ∫ x : Fin n → Space H T,
            (∏ i ∈ S', yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x, t) : GraphSpace n m H T)))
              * P (x, t) * G.anchoredWeight 0 z' (x, t) := by
        simp only [htrans]
        rw [integral_finsetSum _ hint]
        exact Finset.sum_congr rfl fun S' _ => integral_const_mul _ _
    _ = exp (-G.zDot z ((x₀, t) : GraphSpace n m H T))
        * (∏ i ∈ S, yCoord (f i).2 (G.anchoredEdgeMap (f i).1 ((x₀, t) : GraphSpace n m H T)))
        * ∫ x : Fin n → Space H T, P (x, t) * G.anchoredWeight 0 0 (x, t) := by
        simp only [G.integral_yProd_zero_lam hG z' ht _ f P hP1 hP2, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.empty_mem_powerset, ite_true, Finset.sdiff_empty, hyh]

end HTProof
