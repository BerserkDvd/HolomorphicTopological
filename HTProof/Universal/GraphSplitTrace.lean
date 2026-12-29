module

public import HTProof.Universal.GraphFixedExterior
public import HTProof.Universal.GraphSplitIntegral

/-!
# The fixed exterior trace in split coordinates

Layer U, statement U8(d). Reindex the actual box slice by inner edges,
including its marked edge, with no assumption on their order. This gives
an absolutely convergent formula for the trace at every positive exterior
time, with only inner and outer moments in the integrand.
-/

@[expose] public section

namespace HTProof.Graph.Split

open Complex MeasureTheory Filter Topology BoxTrace

variable {n m s r a b H T k : ℕ} {G : Graph (n + 1) (m + 1)}
  (S : G.Split s r (a + 1) b) {E : Finset (Fin (m + 1))}
  (hE : ∀ i, i ∈ E ↔ ∃ j, S.ein j = i)
  {f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

/-- The inner edge numbering, as a bijection onto the marked set. -/
noncomputable abbrev markEquiv : Fin (a + 1) ≃ ↥E :=
  Equiv.ofBijective (fun i => ⟨S.ein i, (hE _).mpr ⟨i, rfl⟩⟩) (by
    refine ⟨fun _ _ h => S.ein_injective (congrArg Subtype.val h), fun i => ?_⟩
    obtain ⟨j, hj⟩ := (hE _).mp i.prop
    exact ⟨j, Subtype.ext hj⟩)

noncomputable def ratioEquiv (e : Fin (a + 1)) : Fin a ≃ ↥(E.erase (S.ein e)) :=
  Equiv.ofBijective (fun i => ⟨S.ein (e.succAbove i), Finset.mem_erase.mpr
    ⟨fun h => Fin.succAbove_ne e i (S.ein_injective h), (hE _).mpr ⟨_, rfl⟩⟩⟩) (by
    refine ⟨fun _ _ h => Fin.succAbove_right_injective (S.ein_injective
      (congrArg Subtype.val h)), fun i => ?_⟩
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp i.prop
    obtain ⟨j, hj⟩ := (hE _).mp hi
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (show j ≠ e from fun h =>
      hne (hj.symm.trans (congrArg _ h)))
    exact ⟨l, Subtype.ext hj⟩)

def exteriorTimes (τ : ↥(Eᶜ) → ℝ) (j : Fin b) : ℝ :=
  τ ⟨S.eout j, Finset.mem_compl.mpr (fun h => by
    obtain ⟨i, hi⟩ := (hE _).mp h
    exact S.ein_ne_eout i j hi)⟩

theorem collisionTimes_merge (τ : ↥(Eᶜ) → ℝ) (e : Fin (a + 1)) (L : ℝ)
    (u : ↥(E.erase (S.ein e)) → ℝ) :
    collisionTimes (S.markEquiv hE e) L τ u =
      S.mergeT (L • faceTimes e (u ∘ S.ratioEquiv hE e)) (S.exteriorTimes hE τ) := by
  funext i
  obtain ⟨j, rfl⟩ := S.edge.symm.surjective i
  rcases j with j | j
  · change collisionTimes _ _ _ _ (S.ein j) = S.mergeT _ _ (S.ein j)
    rw [mergeT_ein, Pi.smul_apply, smul_eq_mul]
    unfold collisionTimes
    rw [dite_eq_left ((hE _).mpr ⟨j, rfl⟩)]
    by_cases hj : j = e
    · subst j
      rw [dite_eq_left (show S.ein e = (S.markEquiv hE e).val from rfl), faceTimes_same, mul_one]
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [dite_eq_right (show S.ein (e.succAbove l) ≠ (S.markEquiv hE e).val from
      fun h => hj (S.ein_injective h)), faceTimes_succAbove]
    rfl
  · change collisionTimes _ _ _ _ (S.eout j) = S.mergeT _ _ (S.eout j)
    have hn : S.eout j ∉ E := fun h => by
      obtain ⟨l, hl⟩ := (hE _).mp h
      exact S.ein_ne_eout l j hl
    unfold collisionTimes
    rw [mergeT_eout, dite_eq_right hn]
    rfl

theorem integral_cube_equiv {ι : Type} [Fintype ι] (σ : Fin a ≃ ι)
    (g : (Fin a → ℝ) → ℂ) :
    (∫ u in cube ι 1, g (u ∘ σ)) = ∫ p in timeCube a, g p := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin a => ℝ) σ.symm
  have hφ (u : ι → ℝ) : φ u = u ∘ σ := by
    funext j
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin a => ℝ) σ.symm u (σ j)
    rw [σ.symm_apply_apply] at h
    exact h
  have hpre : φ ⁻¹' timeCube a = cube ι 1 := by
    ext u
    simp only [Set.mem_preimage, hφ, timeCube, cube, region, Set.mem_pi, Set.mem_univ,
      true_implies, Pi.zero_apply, Function.comp_apply]
    exact (σ.surjective.forall (p := fun i => u i ∈ Set.Ioc 0 1)).symm
  have hmp : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin a => ℝ) σ.symm
  have h := hmp.setIntegral_preimage_emb φ.measurableEmbedding g (timeCube a)
  simpa only [hpre, Function.comp_def, hφ] using h

theorem fixedExterior_eq (q : Fin k → Fin (m + 1) × Fin H) (τ : ↥(Eᶜ) → ℝ) (L : ℝ) :
    G.fixedExterior f q E τ L =
      ∑ e, ∫ p in timeCube a, S.splitFace f q e (S.exteriorTimes hE τ) L p := by
  have he : E.card - 1 = a := by
    have h := Fintype.card_congr (S.markEquiv hE)
    simp only [Fintype.card_fin, Fintype.card_coe] at h
    omega
  rw [fixedExterior, ← (S.markEquiv hE).sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← integral_cube_equiv (S.ratioEquiv hE e)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  erw [he, S.collisionTimes_merge hE τ e L u]
  rfl

/-- The actual sum of all marked inner faces at fixed exterior times. -/
noncomputable def splitTrace
    (f : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) (τ : Fin b → ℝ) : ℂ :=
  ∑ e, ∫ p in timeCube a, S.limitFace f q e τ p

theorem tendsto_fixedExterior (hg : G.Connected) (hd : 0 < H + T) (hf : IsTestData f)
    (hl : S.inner.Laman H T) (hout : S.outer.Connected)
    (q : Fin k → Fin (m + 1) × Fin H) (τ : ↥(Eᶜ) → ℝ) (hτ : ∀ j, 0 < τ j) :
    Tendsto (G.fixedExterior f q E τ) (𝓝[>] 0)
      (𝓝 (S.splitTrace f q (S.exteriorTimes hE τ))) := by
  simp_rw [show G.fixedExterior f q E τ = _ from funext (S.fixedExterior_eq hE (f := f) q τ)]
  exact tendsto_finsetSum _ fun e _ => S.tendsto_splitFace_integral hg hd hf hl hout q e
    (τ := S.exteriorTimes hE τ) (fun _ => hτ _)

end HTProof.Graph.Split
