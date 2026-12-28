module

public import HTProof.Universal.GraphScalarCollision
public import HTProof.Universal.GraphSplitMoment

/-!
# Scalar test moments at a proper collision

Layer U, statement U8(d). Integrate the common translation first.
The resulting test of the relative coordinates is continuous and bounded
regardless of which vertex carries the support condition. The inner
Gaussian then factors out and the quotient carries the restricted test.
-/

@[expose] public section

namespace HTProof

open MeasureTheory Complex Filter Topology

theorem Enveloped.comp_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → ℝ} {f : E → ℂ}
    (hf : Enveloped g f) (A : F →L[ℝ] E) : Enveloped (g ∘ A) (f ∘ A) := by
  refine ⟨hf.1.comp A.contDiff, fun k => ?_⟩
  obtain ⟨B, hB⟩ := hf.2 k
  refine ⟨B * ∏ _ : Fin k, ‖A‖, fun x => ?_⟩
  rw [A.iteratedFDeriv_comp_right hf.1 x (by exact_mod_cast le_top), Function.comp_apply,
    mul_right_comm]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_right (hB _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

variable {n M s r a b H T : ℕ} {v : Fin (n + 1)}
  {f : (Fin (n + 1) → Space H T) → ℂ}

theorem Graph.testMoment_nil_eq (G : Graph (n + 1) M) (hg : G.Connected)
    {t : Fin M → ℝ} (ht : ∀ i, 0 < t i)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (q : Fin 0 → Fin M × Fin H) (R : Finset (Fin M × Fin T)) :
    G.testMoment f q R t =
      ∫ y : Fin n → Space H T, (∫ z, f (fromOrigin y z)) * G.gaussFun R t y := by
  have hi := (G.lift_tame hg ht hf).integrable_mul_ysProd ht Finset.univ q R
  rw [testMoment, integral_fromOrigin _ hi]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [← integral_mul_const, ← G.gaussFun_eq R ht]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have he (i : Fin M) : G.lift.anchoredEdgeMap i (fromOrigin y z, t) =
      G.anchoredEdgeMap i (y,t) := by
    simpa [scaleST_apply] using G.lift_edge_fromOrigin i y z 1 t
  simp [ysProd, anchoredWeight, planeWave, he]

namespace Graph.Split

variable {G : Graph (n + 1) M} (S : G.Split s r a b)

noncomputable def restrictTest (f : (Fin (n + 1) → Space H T) → ℂ)
    (x : Fin (r + 1) → Space H T) : ℂ := f (x ∘ outIdx S.vert)

theorem enveloped_restrictTest
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f) :
    Enveloped (fun x => Real.exp (-(Graph.pin (outIdx S.vert v)).quad x fun _ => 1))
      (S.restrictTest f) := by
  let A : (Fin (r + 1) → Space H T) →L[ℝ] (Fin (n + 1) → Space H T) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (outIdx S.vert i)
  have h := hf.comp_linear A
  simp only [Function.comp_def, Graph.quad_pin] at h ⊢
  exact h

theorem fromOrigin_merge_zero (y : Fin r → Space H T) (z : Space H T) :
    fromOrigin (S.merge 0 y) z = fromOrigin y z ∘ outIdx S.vert := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [fromOrigin_last]
  | cast i =>
    rw [fromOrigin_cast, Function.comp_apply, outIdx_castSucc, merge]
    cases S.vert i <;> simp [fromOrigin_last, fromOrigin_cast]

theorem tendsto_testMoment_nil (hin : S.inner.Connected) (hout : S.outer.Connected)
    (hg : G.Connected) {u : Fin a → ℝ} (hu : ∀ i, 0 < u i)
    {τ : Fin b → ℝ} (hτ : ∀ j, 0 < τ j)
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (q : Fin 0 → Fin M × Fin H) (R : Finset (Fin M × Fin T)) :
    Tendsto (fun ε : ℝ => ((ε ^ ((2 * H + T) * s) : ℝ) : ℂ)⁻¹ *
      G.testMoment f q R (S.mergeT (fun i => ε ^ 2 * u i) τ)) (𝓝[>] 0)
      (𝓝 (S.inner.sMoment H (S.inR R) u *
        S.outer.testMoment (S.restrictTest f) Fin.elim0 (S.outR R) τ)) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le
  have hi : Integrable (fun z : Space H T => C * Real.exp (-Space.esq z)) volume := by
    simpa using (integrable_exp_esq (H := H) (T := T) (t := 1 / 2) (by norm_num)).const_mul C
  have hb (x : Fin (n + 1) → Space H T) : ‖f x‖ ≤ C * Real.exp (-Space.esq (x v)) := by
    simpa only [Graph.quad_pin, div_one] using hC x
  obtain ⟨hc, hbd⟩ := continuous_translation_average v hf.1.continuous hi hb
  have h := S.tendsto_weightedMoment hin hout hu hτ R hc hbd
  rw [S.outer.testMoment_nil_eq hout hτ (S.enveloped_restrictTest hf)]
  simp only [fromOrigin_merge_zero, restrictTest] at h ⊢
  refine h.congr' (eventually_nhdsWithin_of_forall fun ε he => ?_)
  have hp : ∀ i, 0 < S.mergeT (fun j => ε ^ 2 * u j) τ i := by
    intro i
    unfold mergeT
    rcases S.edge i with j | j
    · exact mul_pos (pow_pos he _) (hu j)
    · exact hτ j
  dsimp only
  rw [G.testMoment_nil_eq hg hp hf]

end Graph.Split

end HTProof
