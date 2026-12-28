module

public import HTProof.Universal.GraphPlaneCurrent

/-!
# The plane-wave form at a single collision

Layer U, statement U7. Pull back in the time variables at
fixed scale. For each time coefficient, the localized expression
converges to a finite sum over slots. No sparsity or degree hypothesis
is needed for this local calculation.
-/

@[expose] public section

namespace HTProof.Graph.Split

open Complex MeasureTheory Filter Topology

variable {n M s r a b H T k : ℕ} {G : Graph (n + 1) M} (S : G.Split s r a b)
  {u : Fin a → ℝ} {τ : Fin b → ℝ}
  {B : Fin a → Fin s → ℂ} {D : Fin b → Fin r → ℂ}

noncomputable def planeLimit (T : ℕ) (K : Finset (Fin M))
    (lam : Fin n → Fin H → ℂ) (z : Fin M → Fin H → ℂ)
    (q : Fin k → Fin M × Fin H) (u : Fin a → ℝ) (τ : Fin b → ℝ)
    (B : Fin a → Fin s → ℂ) (D : Fin b → Fin r → ℂ) : ℂ :=
  shiftWeight z q (S.splitCurrent B D lam) * ∑ E : Finset (Slot M H T),
    (S.blowConst K E 0 * slotWeight E (S.mergeT u τ)) *
      (currentProduct E (S.splitCurrent B D lam) *
        (S.inner.sMoment H (S.inR (realPart E)) u * S.outer.sMoment H (S.outR (realPart E)) τ))

theorem tendsto_coeff_omegaD_sq (hg : G.Connected)
    (hin : S.inner.Connected) (hout : S.outer.Connected)
    (hu : ∀ i, 0 < u i) (hτ : ∀ j, 0 < τ j)
    (hB : S.inner.IsResponse u B) (hD : S.outer.IsResponse τ D)
    (T : ℕ) (K : Finset (Fin M)) (lam : Fin n → Fin H → ℂ)
    (z : Fin M → Fin H → ℂ) (q : Fin k → Fin M × Fin H) :
    Tendsto (fun ε : ℝ => ((ε : ℂ) ^ 2) ^ (S.inK K).card * Grassmann.coeff K
      (G.omegaD T lam z q (S.mergeT (ε ^ 2 • u) τ))) (𝓝[>] 0)
      (𝓝 (S.planeLimit T K lam z q u τ B D)) := by
  let t := fun ε : ℝ => S.mergeT (ε ^ 2 • u) τ
  have ht (ε : ℝ) (he : 0 < ε) : ∀ i, 0 < t ε i := S.mergeT_pos hu hτ he
  choose! A hA using fun ε he => G.exists_response hg (ht ε he)
  have hJ := S.tendsto_edgeCurrent hin hout hg hu hτ hB hD hA lam
  have he0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousWithinAt.tendsto
      (x := (0 : ℝ)) (s := Set.Ioi 0)
  let Z := fun (ε : ℝ) (E : Finset (Slot M H T)) =>
    ((ε ^ ((2 * H + T) * s) : ℝ) : ℂ)⁻¹ * G.sMoment H (realPart E) (t ε)
  refine Tendsto.congr' (f₁ := fun ε : ℝ => shiftWeight z q (edgeCurrent (A ε) lam) *
    ∑ E : Finset (Slot M H T), (S.blowConst K E ε * slotWeight E (S.mergeT u τ)) *
      (currentProduct E (edgeCurrent (A ε) lam) * Z ε E)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he
    rw [G.coeff_omegaD_response hg K lam z q (ht ε he) (hA ε he), mul_left_comm
      (((ε : ℂ) ^ 2) ^ (S.inK K).card)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    exact (S.rescaled_slot K E he u τ (currentProduct E (edgeCurrent (A ε) lam))
      (G.sMoment H (realPart E) (t ε))).symm
  unfold planeLimit
  refine ((continuous_shiftWeight z q).continuousAt.tendsto.comp hJ).mul
    (tendsto_finsetSum _ fun E _ => ?_)
  exact (((S.continuous_blowConst K E).tendsto 0 |>.comp he0).mul_const _).mul
    (((continuous_currentProduct E).continuousAt.tendsto.comp hJ).mul
      (S.tendsto_sMoment (H := H) hin hout hu hτ (realPart E)))

/-- All time coefficients, including those with repeated formal shift derivatives. -/
theorem tendsto_coeff_omegaD (hg : G.Connected)
    (hin : S.inner.Connected) (hout : S.outer.Connected)
    (hu : ∀ i, 0 < u i) (hτ : ∀ j, 0 < τ j)
    (hB : S.inner.IsResponse u B) (hD : S.outer.IsResponse τ D)
    (T : ℕ) (K : Finset (Fin M)) (lam : Fin n → Fin H → ℂ)
    (z : Fin M → Fin H → ℂ) (q : Fin k → Fin M × Fin H) :
    Tendsto (fun L : ℝ => (L : ℂ) ^ (S.inK K).card * Grassmann.coeff K
      (G.omegaD T lam z q (S.mergeT (L • u) τ))) (𝓝[>] 0)
      (𝓝 (S.planeLimit T K lam z q u τ B D)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun x hx =>
      Real.sqrt_pos.mpr hx⟩
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ((S.tendsto_coeff_omegaD_sq hg hin hout hu hτ hB hD T K lam z q).comp hs).congr'
    (eventually_nhdsWithin_of_forall fun L hL => ?_)
  simp only [Function.comp_apply, ← Complex.ofReal_pow, Real.sq_sqrt (show 0 < L from hL).le]

end HTProof.Graph.Split
