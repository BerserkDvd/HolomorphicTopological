module

public import HTProof.Universal.PropagatorHeat

/-!
# Lebesgue measure on the positions of two families of points

Layer U, for section 7 of `SPEC.md`. The bulk has the directions `ℂ^h × ℝ^t` along the defect and
the normal directions `ℂ^r × ℝ^s`. The vertices of a graph are described by the positions of all of
them along the defect and the normal positions of those which are not on the defect. So one
integrates over a space `(ι → Space h t) × (κ → Space r s)` with finite types `ι` and `κ`. This is
so for a graph (`JointSpace`), for a set `C` of its vertices (`Inside`) and for the other vertices
(`Spectators`).

The Lebesgue measure on such a space is a σ-finite Haar measure on the Borel sets
(`positions_borel`, `positions_haar`, `positions_sigmaFinite`), and its product with a Haar measure
on a space of parameters is a Haar measure (`parameters_haar`). These facts are instances in the
namespace `HTProof.Graph.Defect`. They follow from instances of Mathlib, but the search for them
exceeds the default bound on the size of an instance.
-/

@[expose] public section

namespace HTProof.Graph.Defect
open MeasureTheory

variable {ι κ : Type} [Fintype ι] [Fintype κ] {h t r s : ℕ}

set_option synthInstance.maxSize 1000 in
/-- The Lebesgue measure on the positions of a finite family of points is σ-finite. -/
scoped instance family_sigmaFinite : SigmaFinite (volume : Measure (ι → Space h t)) :=
  inferInstance

/-- The σ-algebra of the Lebesgue measure on the positions of two finite families of points is that
of the Borel sets. -/
scoped instance positions_borel :
    @BorelSpace ((ι → Space h t) × (κ → Space r s)) _ (MeasureSpace.toMeasurableSpace) :=
  inferInstance

/-- The Lebesgue measure on the positions of two finite families of points is a Haar measure. -/
scoped instance positions_haar :
    (volume : Measure ((ι → Space h t) × (κ → Space r s))).IsAddHaarMeasure :=
  have : (volume : Measure (ι → Space h t)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (κ → Space r s)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  Measure.prod.instIsAddHaarMeasure _ _

/-- The Lebesgue measure on the positions of two finite families of points is σ-finite. -/
scoped instance positions_sigmaFinite :
    SigmaFinite (volume : Measure ((ι → Space h t) × (κ → Space r s))) :=
  inferInstance

set_option synthInstance.maxSize 1000 in
/-- The product of a Haar measure on a space of parameters and the Lebesgue measure on the positions
of two finite families of points is a Haar measure. -/
scoped instance parameters_haar {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (μ : Measure W)
    [μ.IsAddHaarMeasure] :
    (μ.prod (volume : Measure ((ι → Space h t) × (κ → Space r s)))).IsAddHaarMeasure :=
  inferInstance

end HTProof.Graph.Defect
