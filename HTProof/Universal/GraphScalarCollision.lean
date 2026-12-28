module

public import HTProof.Analysis.Diagonal
public import HTProof.Universal.GraphResponse
public import HTProof.Universal.GraphSplitMoment

/-!
# Localization of a scalar test coefficient at fixed time ratios

Layer U, statement U8(d). In a term of the expansion over slots, first replace
all factors of `y` by derivatives, using the response at the fixed ratios of
times. Only then rescale the relative positions. The result is the integral of
the differentiated test on the diagonal times the anchored Gaussian moment.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology

variable {n m H T k : ℕ} {v₀ : Fin (n + 1)} {t : Fin m → ℝ}
  {f : (Fin (n + 1) → Space H T) → ℂ}

/-- Contract the integrated holomorphic jet of the test with the edge currents.
No derivative at the last vertex enters. -/
noncomputable def edgeJet (B : Fin m → Fin n → ℂ) :
    (k : ℕ) → (Fin k → Fin m × Fin H) → ((Fin (n + 1) → Space H T) → ℂ) → ℂ
  | 0, _, f => ∫ z, f (fun _ => z)
  | k + 1, q, f => ∑ v : Fin n, B (q 0).1 v *
      edgeJet B k (Fin.tail q) (wirt v.castSucc (q 0).2 f)

variable (G : Graph (n + 1) m)

/-- An individual integral before multiplying by the numerical factors of the slots. -/
noncomputable def Graph.testMoment (f : (Fin (n + 1) → Space H T) → ℂ)
    (q : Fin k → Fin m × Fin H) (R : Finset (Fin m × Fin T)) (t : Fin m → ℝ) : ℂ :=
  ∫ x, f x * (G.lift.ysProd Finset.univ q R (x, t) * G.lift.anchoredWeight 0 0 (x, t))

theorem Graph.lift_tame (hG : G.Connected) (ht : ∀ e, 0 < t e)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v₀).quad x fun _ => 1)) f) :
    G.lift.Tame t f :=
  (G.lift.gaussEnv_append (Graph.pin v₀) (hG.lift_append_pin v₀) ht
    (fun _ => one_pos)).tame (fun _ => (Real.exp_pos _).le) hf

theorem Graph.testMoment_succ {B : Fin m → Fin n → ℂ} (hB : G.IsResponse t B)
    (ht : ∀ e, 0 < t e) (hf : G.lift.Tame t f)
    (q : Fin (k + 1) → Fin m × Fin H) (R : Finset (Fin m × Fin T)) :
    G.testMoment f q R t = ∑ v : Fin n, B (q 0).1 v *
      G.testMoment (wirt v.castSucc (q 0).2 f) (Fin.tail q) R t := by
  have hΨ := G.lift.isWeight_ysProd (T := T) ht (q 0).2 Finset.univ (Fin.tail q) R
  unfold Graph.testMoment
  rw [← hB.integral_yCoord hΨ hf (q 0).1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Graph.ysProd, Fin.prod_univ_succ, Fin.tail]
  ring

theorem Graph.lift_edge_fromOrigin (e : Fin m) (y : Fin n → Space H T)
    (z : Space H T) (r : ℝ) (t : Fin m → ℝ) :
    G.lift.anchoredEdgeMap e (fromOrigin (r • y) z, r ^ 2 • t) =
      scaleST r (G.anchoredEdgeMap e (y, t)) := by
  have hp (v : Fin (n + 1)) : fromOrigin (r • y) z v = r • anchorPos n H T y v + z := by
    refine Fin.lastCases ?_ (fun i => ?_) v
    · simp only [fromOrigin_last, anchorPos_last, smul_zero, zero_add]
    · rw [fromOrigin_cast, anchorPos_castSucc, Pi.smul_apply]
  rw [G.lift_anchoredEdgeMap, G.edgeMap_apply, scaleST_apply]
  refine Prod.ext ?_ rfl
  simp only [hp, add_sub_add_right_eq_sub, G.anchoredEdgeMap_fst, Graph.anchoredDiff_apply,
    smul_sub]

theorem Graph.integrable_sMoment (hG : G.Connected) (ht : ∀ e, 0 < t e)
    (R : Finset (Fin m × Fin T)) :
    Integrable (fun y : Fin n → Space H T =>
      G.sProd R (y, t) * G.anchoredWeight 0 0 (y, t)) volume := by
  have h := (G.gauss1_anchoredWeight (H := H) (T := T) hG 0 0).mul_poly1
    (Poly1.finset_prod R (fun j p => sCoord j.2 (G.anchoredEdgeMap j.1 p))
      fun j _ => (poly2_sCoord (G.anchoredEdgeMap j.1) j.1 (fun _ => rfl) j.2).1)
  refine (h.integrable_fibre (μ := volume) ht).congr (.of_forall fun y => ?_)
  exact mul_comm _ _

/-- After eliminating the holomorphic factors, the rescaled Gaussian integral
samples just the value of the test along the diagonal. -/
theorem Graph.tendsto_testMoment_nil (hG : G.Connected) (ht : ∀ e, 0 < t e)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v₀).quad x fun _ => 1)) f)
    (q : Fin 0 → Fin m × Fin H) (R : Finset (Fin m × Fin T)) :
    Tendsto (fun r : ℝ => (r ^ Module.finrank ℝ (Fin n → Space H T))⁻¹ •
      G.testMoment f q R (r ^ 2 • t)) (𝓝[>] 0)
      (𝓝 ((∫ z, f (fun _ => z)) * G.sMoment H R t)) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le
  have hi : Integrable (fun z : Space H T => C * Real.exp (-Space.esq z)) volume := by
    simpa using (integrable_exp_esq (H := H) (T := T) (t := 1 / 2) (by norm_num)).const_mul C
  have hb (x : Fin (n + 1) → Space H T) : ‖f x‖ ≤ C * Real.exp (-Space.esq (x v₀)) := by
    simpa only [Graph.quad_pin, div_one] using hC x
  refine tendsto_integral_fromOrigin v₀ hf.1.continuous hi hb (G.integrable_sMoment hG ht R)
    (fun r x => f x * (G.lift.ysProd Finset.univ q R (x, r ^ 2 • t) *
      G.lift.anchoredWeight 0 0 (x, r ^ 2 • t))) ?_ ?_
  · intro r hr
    have hp : ∀ e, 0 < (r ^ 2 • t) e := fun e => mul_pos (pow_pos hr _) (ht e)
    exact (G.lift_tame hG hp hf).integrable_mul_ysProd hp Finset.univ q R
  · intro r hr y z
    simp [-scaleST_apply, Graph.ysProd, Graph.sProd, Graph.anchoredWeight, planeWave, G.lift_edge_fromOrigin,
      sCoord_scaleST hr, weightAt_scaleST hr]

/-- **Scalar localization for U8(d), with all holomorphic insertions.**
The common power is the Jacobian of the relative positions, independent of
the length of the word. -/
theorem Graph.tendsto_testMoment (hG : G.Connected) (ht : ∀ e, 0 < t e)
    {B : Fin m → Fin n → ℂ} (hB : G.IsResponse t B)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v₀).quad x fun _ => 1)) f)
    (q : Fin k → Fin m × Fin H) (R : Finset (Fin m × Fin T)) :
    Tendsto (fun r : ℝ => (r ^ (n * (2 * H + T)))⁻¹ • G.testMoment f q R (r ^ 2 • t))
      (𝓝[>] 0) (𝓝 (edgeJet B k q f * G.sMoment H R t)) := by
  induction k generalizing f with
  | zero =>
    have hN : Module.finrank ℝ (Fin n → Space H T) = n * (2 * H + T) := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, finrank_space]
    rw [edgeJet, ← hN]
    exact G.tendsto_testMoment_nil hG ht hf q R
  | succ k ih =>
    rw [edgeJet, Finset.sum_mul]
    have h := tendsto_finsetSum Finset.univ (fun v _ =>
      (ih (hf.wirt v.castSucc (q 0).2) (Fin.tail q)).const_mul (B (q 0).1 v))
    simp only [mul_assoc] at h ⊢
    refine h.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
    have hp : ∀ e, 0 < (r ^ 2 • t) e := fun e => mul_pos (pow_pos hr _) (ht e)
    simp only [G.testMoment_succ (hB.scale (r ^ 2)) hp (G.lift_tame hG hp hf) q R,
      Finset.smul_sum, mul_smul_comm]

end HTProof
