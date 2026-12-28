module

public import HTProof.Analysis.Growth
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute integrability on a product with a compact base

Layer A, for D2(a). A uniform Gaussian bound on the fibre and
continuity over a compact set of parameters give joint integrability.
-/

@[expose] public section

namespace HTProof

open MeasureTheory

variable {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [FiniteDimensional ℝ M] [MeasurableSpace M] [BorelSpace M]

theorem Gauss1.integrable_product {U K : Set M} {f : X × M → ℂ}
    (hf : Gauss1 U f) (hK : IsCompact K) (hk : K ⊆ U)
    (μ : Measure X) [μ.IsAddHaarMeasure] (ν : Measure M) [IsLocallyFiniteMeasure ν] :
    IntegrableOn f (Set.univ ×ˢ K) (μ.prod ν) := by
  obtain ⟨B,c,C,hc,he⟩ := (hf.2 K hK hk).1
  have h1 : IntegrableOn (fun _ => (1 : ℝ)) K ν :=
    continuousOn_const.integrableOn_compact hK
  have h := ((integrable_exp_norm μ B hc).const_mul C).mul_prod h1
  rw [← (Measure.restrict_univ : μ.restrict Set.univ = μ),Measure.prod_restrict] at h
  rw [IntegrableOn]
  have hcont : ContinuousOn f (Set.univ ×ˢ K) :=
    fun p hp => (hf.1 p.1 p.2 (hk hp.2)).continuousAt.continuousWithinAt
  refine h.mono' ?_ ?_
  · exact hcont.aestronglyMeasurable (MeasurableSet.univ.prod hK.measurableSet)
  · filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hK.measurableSet)] with p hp
    simpa only [mul_one] using he p.1 p.2 hp.2

end HTProof
end
