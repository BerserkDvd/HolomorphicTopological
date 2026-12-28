module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The integral over a box whose lower corner tends to the origin

Layer A of `SPEC.md`: no graph and no field appears here.

`tendsto_setIntegral_Icc_const`: for a function integrable on the cube `(0, L]^N`, the integral
over the box `[ε, L]^N` tends to the integral over the cube as `ε → 0` from above.
-/

@[expose] public section

namespace HTProof

open MeasureTheory Filter Topology

/-- For a function integrable on `(0, L]^N`, the integral over `[ε, L]^N` tends to the integral
over `(0, L]^N` as `ε → 0` from above. -/
theorem tendsto_setIntegral_Icc_const {N : ℕ} {c : (Fin N → ℝ) → ℂ} {L : ℝ}
    (hint : IntegrableOn c (Set.pi Set.univ fun _ : Fin N => Set.Ioc (0 : ℝ) L) volume) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Icc (fun _ : Fin N => ε) (fun _ => L), c t) (𝓝[>] 0)
      (𝓝 (∫ t in Set.pi Set.univ fun _ : Fin N => Set.Ioc (0 : ℝ) L, c t)) := by
  obtain ⟨cube, hcube⟩ : ∃ cube : Set (Fin N → ℝ),
      cube = Set.pi Set.univ fun _ : Fin N => Set.Ioc (0 : ℝ) L := ⟨_, rfl⟩
  obtain ⟨box, hbox⟩ : ∃ box : ℝ → Set (Fin N → ℝ),
      box = fun ε => Set.Icc (fun _ : Fin N => ε) (fun _ => L) := ⟨_, rfl⟩
  have hmeas : MeasurableSet cube := by
    rw [hcube]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  rw [← hcube] at hint ⊢
  have hsub : ∀ ε : ℝ, 0 < ε → box ε ⊆ cube := by
    intro ε hε t ht
    rw [hbox] at ht
    rw [hcube]
    intro e _
    exact ⟨lt_of_lt_of_le hε (ht.1 e), ht.2 e⟩
  have hboxm : ∀ ε : ℝ, MeasurableSet (box ε) := fun ε => by
    rw [hbox]
    exact measurableSet_Icc
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict cube)
    (l := 𝓝[>] (0 : ℝ)) (F := fun ε t => (box ε).indicator c t) (f := c)
    (fun t => ‖c t‖) ?_ ?_ hint.norm ?_
  · have hF : ∀ ε : ℝ, 0 < ε → ∫ t in cube, (box ε).indicator c t
        = ∫ t in Set.Icc (fun _ : Fin N => ε) (fun _ => L), c t := by
      intro ε hε
      rw [integral_indicator (hboxm ε), Measure.restrict_restrict (hboxm ε),
        Set.inter_eq_left.mpr (hsub ε hε), hbox]
    refine Tendsto.congr' ?_ hlim
    exact eventually_nhdsWithin_of_forall fun ε hε => hF ε hε
  · exact Filter.Eventually.of_forall fun ε => hint.aestronglyMeasurable.indicator (hboxm ε)
  · refine Filter.Eventually.of_forall fun ε => Filter.Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ box ε
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact norm_nonneg _
  · refine (ae_restrict_iff' hmeas).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    rw [hcube] at ht
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, t ∈ box ε := by
      have h1 : ∀ e : Fin N, ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ t e := fun e =>
        Filter.mem_of_superset (Ioc_mem_nhdsGT (ht e (Set.mem_univ e)).1) fun ε hε => hε.2
      filter_upwards [Filter.eventually_all.mpr h1] with ε hε
      rw [hbox]
      exact ⟨fun e => hε e, fun e => (ht e (Set.mem_univ e)).2⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with ε hε
    rw [Set.indicator_of_mem hε]

end HTProof
