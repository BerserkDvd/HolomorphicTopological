module

public import HTProof.Universal.GraphCollisionDensity
public import HTProof.Universal.GraphContract
public import HTProof.Universal.GraphSplitSlots
public import HTProof.Universal.GraphSplitSymbol

/-!
# The marked coefficient at fixed inner ratios and exterior times

Layer U, statement U8(d). For a split graph with a Laman inner graph
the marked coefficient has a scaled limit. The formula uses the signed
incidence substitution, the inner Gaussian moments and quotient moments
of restricted derivatives. No limit or response matrix of the full graph
occurs on the right.
-/

@[expose] public section

namespace HTProof.Graph.Split

open Complex MeasureTheory Filter Topology

variable {n m s r a b H T k : ℕ} {G : Graph (n + 1) (m + 1)}
  (S : G.Split s r (a + 1) b)
  {f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}
  {u : Fin (a + 1) → ℝ} {τ : Fin b → ℝ} {B : Fin (a + 1) → Fin s → ℂ}

noncomputable def collisionCoeff
    (f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (a + 1))
    (u : Fin (a + 1) → ℝ) (τ : Fin b → ℝ) (B : Fin (a + 1) → Fin s → ℂ) : ℂ :=
  ∑ I, ∑ D : Finset (Slot (m + 1) H T),
    (-1) ^ k * (G.lift.slotConst (testFunctional (Finset.univ.erase (S.ein e)) I) D *
      slotWeight D (S.mergeT u τ)) *
      (S.inner.sMoment H (S.inR (realPart D)) u *
        S.mixedJet (realPart D) τ (Form.coeff I f) (∏ i, S.letterSymbol B (slotWord D q i)))

theorem tendsto_coeff_wD_sq (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (hl : S.inner.Laman H T) (hout : S.outer.Connected) (q : Fin k → Fin (m + 1) × Fin H)
    (e : Fin (a + 1)) (hu : ∀ i, 0 < u i) (hτ : ∀ j, 0 < τ j) (hB : S.inner.IsResponse u B) :
    Tendsto (fun ε : ℝ => (ε ^ 2) ^ a • Grassmann.coeff (Finset.univ.erase (S.ein e))
      (G.wD f q (S.mergeT (ε ^ 2 • u) τ))) (𝓝[>] 0) (𝓝 (S.collisionCoeff f q e u τ B)) := by
  obtain ⟨v, hv⟩ := hf.exists_enveloped
  have hin := hl.connected hd (Nat.succ_pos _)
  refine Tendsto.congr' (f₁ := fun ε : ℝ =>
    ∑ I, ∑ D : Finset (Slot (m + 1) H T), (ε ^ 2) ^ a •
      ((-1) ^ k * (G.lift.slotConst (testFunctional (Finset.univ.erase (S.ein e)) I) D *
        slotWeight D (S.mergeT (ε ^ 2 • u) τ)) * G.testMoment (Form.coeff I f) (slotWord D q)
          (realPart D) (S.mergeT (ε ^ 2 • u) τ)))
    (eventually_nhdsWithin_of_forall fun ε hε => ?_) ?_
  · have hp : ∀ i, 0 < S.mergeT (ε ^ 2 • u) τ i := S.mergeT_pos hu hτ hε
    simp only [G.coeff_wD_eq_testMoments hg hf q hp, Finset.smul_sum]
  unfold collisionCoeff
  refine tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun D _ => ?_
  by_cases hD : G.lift.slotConst (testFunctional (Finset.univ.erase (S.ein e)) I) D = 0
  · simp only [hD, zero_mul, mul_zero, smul_zero]
    exact tendsto_const_nhds
  have h := (S.tendsto_testMoment_symbol (realPart D) hin hout hg hu hτ hB
    (hv I) (slotWord D q)).const_mul
      ((-1 : ℂ) ^ k * (G.lift.slotConst (testFunctional (Finset.univ.erase (S.ein e)) I) D *
        slotWeight D (S.mergeT u τ)))
  refine h.congr' (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  have hne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < ε from hε).ne'
  have he : S.mergeT (fun i => ε ^ 2 * u i) τ = S.mergeT (ε ^ 2 • u) τ := rfl
  simp only [he, S.slotWeight_merge]
  rw [← slotWeight_scale (S.inR D) (S.inR_card e I D hD) (S.inner_slot_saturation e I D hl hD)
    u (show 0 < ε from hε), Nat.mul_comm (2 * H + T) s]
  simp only [Complex.real_smul, Complex.ofReal_pow]
  field_simp

/-- Fixed-ratio limit of the actual marked time coefficient, for every
test, every shift word and positive exterior times. -/
theorem tendsto_marked_wD (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (hl : S.inner.Laman H T) (hout : S.outer.Connected) (q : Fin k → Fin (m + 1) × Fin H)
    (e : Fin (a + 1)) (hu : ∀ i, 0 < u i) (hτ : ∀ j, 0 < τ j) (hB : S.inner.IsResponse u B) :
    Tendsto (fun L : ℝ => (L : ℂ) ^ a * Grassmann.coeff Finset.univ
      (Grassmann.θ (S.ein e) * G.wD f q (S.mergeT (L • u) τ))) (𝓝[>] 0)
      (𝓝 ((-1 : ℂ) ^ (S.ein e).val * S.collisionCoeff f q e u τ B)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun x hx =>
      Real.sqrt_pos.mpr hx⟩
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h := (S.tendsto_coeff_wD_sq hg hd hf hl hout q e hu hτ hB).comp hs
  refine (h.const_mul ((-1 : ℂ) ^ (S.ein e).val)).congr'
    (eventually_nhdsWithin_of_forall fun L hL => ?_)
  simp only [Function.comp_apply, Real.sq_sqrt (show 0 < L from hL).le]
  simp only [Complex.real_smul,
    Complex.ofReal_pow, Grassmann.coeff_univ_θ_mul_eq]
  ring

end HTProof.Graph.Split
