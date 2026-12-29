module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The differential of `x/√t`

Layer U, for statement D13 of `SPEC.md`. In a topological direction the propagator with the time `t`
depends on `x/√t`, whose differential is `dx/√t + x (rootSlope t) dt`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic

/-- The differential of `x/√t` is `dx/√t` plus `x` times this number times `dt`. -/
def rootSlope (t : ℝ) : ℝ := -(1 / (2 * Real.sqrt t)) / Real.sqrt t ^ 2

end HTProof.Graph.Defect.Intrinsic

end
