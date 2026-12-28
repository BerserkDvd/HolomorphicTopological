module

public import HTProof.Analysis.RadialHeatIntegral

/-!
# Positive-time Schwinger slabs

Layer A. With a strictly positive lower time cutoff, radial heat integrals
are smooth in the radius on the entire real line. In particular
differentiation is valid on the spatial diagonal before removing the
cutoff.
-/

@[expose] public section
noncomputable section

namespace HTProof.RadialHeat

open Filter Topology MeasureTheory Set

theorem slab_integrable (r a : ℝ) {ε L : ℝ} (hε : 0 < ε) :
    IntegrableOn (density r a) (Icc ε L) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have hp := hε.trans_le ht.1
  have he : ContinuousAt (fun u : ℝ => -a / u) t :=
    continuousAt_const.div continuousAt_id hp.ne'
  have hh : ContinuousAt (fun u : ℝ => u ^ r * Real.exp (-a / u)) t :=
    (Real.continuousAt_rpow_const t r (.inl hp.ne')).mul he.rexp
  refine (hh.congr ?_).continuousWithinAt
  filter_upwards [lt_mem_nhds hp] with u hu
  exact (density_pos hu).symm

def slab (r ε L a : ℝ) : ℝ :=
  ∫ t in Icc ε L, density r a t

theorem slab_deriv (r ε L a : ℝ) (hε : 0 < ε) :
    HasDerivAt (slab r ε L) (-slab (r-1) ε L a) a := by
  let μ := volume.restrict (Icc ε L)
  have hs : Ioi (a-1) ∈ 𝓝 a := Ioi_mem_nhds (by linarith)
  have hμ : ∀ᵐ t ∂μ, t ∈ Icc ε L := ae_restrict_mem measurableSet_Icc
  have hF : ∀ᶠ b in 𝓝 a, AEStronglyMeasurable (density r b) μ :=
    .of_forall fun b => (slab_integrable r b hε).aestronglyMeasurable
  have hB : Integrable (density (r-1) (a-1)) μ := slab_integrable _ _ hε
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun b t => density r b t)
    (F' := fun b t => -density (r-1) b t)
    (bound := density (r-1) (a-1)) hs hF
    (slab_integrable r a hε) ((slab_integrable (r-1) a hε).neg.aestronglyMeasurable)
    (hμ.mono fun t ht b hb => by
      rw [norm_neg]; exact abs_density_le _ (hε.trans_le ht.1) hb.le)
    hB (hμ.mono fun t ht b _ => density_deriv r b (hε.trans_le ht.1))
  simpa only [slab,μ,integral_neg] using! hh.2

theorem slab_smooth (r ε L : ℝ) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (slab r ε L) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing r with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun a => (slab_deriv r ε L a hε).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun a => (slab_deriv r ε L a hε).differentiableAt, by simp,?_⟩
    have he : deriv (slab r ε L) = fun a => -slab (r-1) ε L a :=
      funext fun a => (slab_deriv r ε L a hε).deriv
    rw [he]
    exact (ih (r-1)).neg

end HTProof.RadialHeat
end
