module

public import HTProof.Universal.SingleVertex

/-!
# The integrand of an amplitude at fixed times and positions

Layer U, for statement U8 of `SPEC.md`, section 3. The integrand of an amplitude is the coefficient
of all the differentials of the times (`Graph.heatTop`). It is the integral over the positions of
the function `Graph.heatPosition` (`Graph.heatTop_eq`). The function `Graph.markedHeatPosition` is
the same for the coefficient in which the differential of one time is left out. It belongs to a face
of the box of times.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

open MeasureTheory Filter Topology
open scoped Classical

variable {s a H T : ℕ} (G : Graph s a)

open Grassmann

variable (x : Fin s → Space H T) {t : Fin a → ℝ}

/-- The linear functional on forms in the differentials of the positions: multiply by the
propagators at the positions `x` and the times `t`, integrate over the differentials of the
positions, and take the coefficient of all the differentials of the times. -/
def heatEval (t : Fin a → ℝ) : Grassmann (PosDir s H T) →ₗ[ℂ] ℂ :=
  (Grassmann.coeff Finset.univ ∘ₗ fibreMap s a H T).comp
    ((LinearMap.mulRight ℂ (G.lift.anchoredForm 0 0 (x,t))).comp posEmbed.toLinearMap)

/-- The functional `heatEval`, written out. -/
theorem heatEval_apply (t : Fin a → ℝ) (X : Grassmann (PosDir s H T)) :
    G.heatEval x t X = (Grassmann.coeff Finset.univ ∘ₗ fibreMap s a H T)
      (posEmbed X * G.lift.anchoredForm 0 0 (x,t)) := by
  simp only [heatEval,LinearMap.comp_apply,LinearMap.mulRight_apply,AlgHom.toLinearMap_apply]

end HTProof.Graph

namespace HTProof.Graph

open MeasureTheory Filter Topology
open scoped Classical

variable {s a H T k : ℕ} (G : Graph s a)

variable (A : TestForm s H T)
variable (p : Fin k → Fin a × Fin H)

/-- The coefficient of all the differentials of the times in the integral over the positions of the
test form `A` times the propagators, with derivatives in the shifts along the word `p`. -/
def heatTop (t : Fin a → ℝ) := Grassmann.coeff Finset.univ (G.wD A p t)

/-- The function of the positions `x` whose integral is `heatTop`. -/
def heatPosition (t : Fin a → ℝ) (x : Fin s → Space H T) :=
  G.lift.zFactor p (x,t) * G.heatEval x t (A x)

/-- **The coefficient `heatTop` is the integral of `heatPosition` over the positions.** -/
theorem heatTop_eq (t : Fin a → ℝ) :
    G.heatTop A p t = ∫ x, G.heatPosition A p t x := by
  rw [heatTop,wD_eq_wA,coeff_wA_eq_integral]
  simp only [heatPosition,heatEval_apply,LinearMap.comp_apply]

end HTProof.Graph

namespace HTProof.Graph

open MeasureTheory Filter Topology
open scoped Classical
open Grassmann GraphDir

variable {n m H T : ℕ}

/-- The linear functional on forms in all variables which integrates over the differentials of the
positions and takes the coefficient of all the differentials of the times. -/
def heatTrace (n m H T : ℕ) := Grassmann.coeff Finset.univ ∘ₗ fibreMap n m H T

end HTProof.Graph

namespace HTProof.Graph

open Grassmann GraphDir
open scoped Classical

set_option maxHeartbeats 1000000

variable {s a H T : ℕ} (G : Graph s a)

/-- The analogue of `heatEval` for the coefficient without the differential of the time of the edge
`e`. This differential is multiplied from the left, and the sign is the one of moving it past the
differentials of the `s` positions. -/
def markedHeatEval (x : Fin s → Space H T) (t : Fin a → ℝ) (e : Fin a) :
    Grassmann (PosDir s H T) →ₗ[ℂ] ℂ :=
  (-1 : ℂ)^((H+T)*s) • ((Grassmann.coeff Finset.univ ∘ₗ fibreMap s a H T).comp
    ((LinearMap.mulLeft ℂ (θ (time e))).comp
      ((LinearMap.mulRight ℂ (G.lift.anchoredForm 0 0 (x,t))).comp posEmbed.toLinearMap)))

/-- The functional `markedHeatEval`, written out. -/
theorem markedHeatEval_apply (x : Fin s → Space H T) (t : Fin a → ℝ) (e : Fin a)
    (X : Grassmann (PosDir s H T)) :
    G.markedHeatEval x t e X =
      (-1 : ℂ)^((H+T)*s) * (Grassmann.coeff Finset.univ ∘ₗ fibreMap s a H T)
        (θ (time e) * (posEmbed X * G.lift.anchoredForm 0 0 (x,t))) := rfl

variable {k : ℕ} (A : TestForm s H T) (p : Fin k → Fin a × Fin H)

/-- The analogue of `heatPosition`, a function of the positions `x`, for the coefficient without the
differential of the time of the edge `e`. -/
def markedHeatPosition (t : Fin a → ℝ) (e : Fin a) (x : Fin s → Space H T) : ℂ :=
  G.lift.zFactor p (x,t) * G.markedHeatEval x t e (A x)

end HTProof.Graph

end
