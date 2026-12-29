module

public import HTProof.Universal.GraphTightTime
public import HTProof.Universal.HeatDecay

/-!
# The integrand on a face of the cube of times

Layer U, for statement U8(c) of `SPEC.md`, section 3. On the face where the time of the edge `e` is
fixed, the coefficient of the differentials of the other times in the amplitude of a graph is an
integral over the positions, with the function `Graph.markedHeatPosition`
(`Graph.markedHeatPosition_coefficient`). This integral converges for test forms which decay along
auxiliary edges (`Graph.Decay.markedHeatPosition_integrable`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

namespace Graph

open Grassmann GraphDir
open scoped Classical

variable {n m H T k : ℕ} (G : Graph n (m+1))

/-- The linear functional of the integrand which gives the coefficient of the differentials of the
other times: the form is multiplied by the differential of the time of the edge `e`, and the top
coefficient is taken, with a sign. -/
def faceLinear (e : Fin (m+1)) : Grassmann (GraphDir n (m+1) H T) →ₗ[ℂ] ℂ :=
  (-1 : ℂ)^((H+T)*n) • ((heatTrace n (m+1) H T).comp
    (LinearMap.mulLeft ℂ (θ (time e))))

/-- The value of this functional. -/
theorem faceLinear_apply (e : Fin (m+1)) (X : Grassmann (GraphDir n (m+1) H T)) :
    faceLinear (n := n) (H := H) (T := T) e X =
      (-1 : ℂ)^((H+T)*n) * heatTrace n (m+1) H T (θ (time e) * X) := by
  rfl

/-- The flux through the face of the edge `e` as an integral over the positions. -/
theorem wD_marked_box_integrand (a : TestForm n H T) (q : Fin k → Fin (m+1) × Fin H)
    (e : Fin (m+1)) (t : Fin (m+1) → ℝ) :
    coeff Finset.univ (θ e * G.wD a q t) =
      ∫ x, G.boxIntegrand a q (faceLinear e) (x,t) := by
  rw [wD,fibreIntegral_eq_fibre,Form.fibre,marked_integral]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [time_fibre,boxIntegrand,map_smul,smul_eq_mul,mul_smul_comm,faceLinear_apply]
  rfl

end Graph

end HTProof

namespace HTProof.Graph

open MeasureTheory Filter Topology Grassmann
open scoped Classical

set_option maxHeartbeats 1000000

variable {n m H T k : ℕ} (D : Graph n m) (a : TestForm n H T) (p : Fin k → Fin m × Fin H)
  (e : Fin m) (t : Fin m → ℝ)

/-- The same with the integrand `markedHeatPosition`. -/
theorem markedHeatPosition_coefficient :
    coeff Finset.univ (θ e * D.wD a p t) = ∫ x, D.markedHeatPosition a p t e x := by
  cases m with
  | zero => exact e.elim0
  | succ m =>
    rw [D.wD_marked_box_integrand]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [markedHeatPosition,markedHeatEval_apply,boxIntegrand,map_smul,smul_eq_mul,
      D.testForm_eq_lift,zFactor,D.lift_anchoredEdgeMap,faceLinear_apply,heatTrace]

/-- This integral converges absolutely, for test forms which decay along auxiliary edges and
positive times. -/
theorem Decay.markedHeatPosition_integrable (ha : D.Decay a) (ht : ∀ e, 0 < t e) :
    Integrable (D.markedHeatPosition a p t e) := by
  cases m with
  | zero => exact e.elim0
  | succ m =>
    obtain ⟨r,A,τ,hA,hτ,ha⟩ := ha
    have h := (D.lift.gauss1_test A hA hτ ha (faceLinear e) p).integrable_fibre (μ := volume) ht
    refine h.congr (.of_forall fun x => ?_)
    simp only [markedHeatPosition,markedHeatEval_apply,faceLinear_apply,zFactor,
      heatTrace]

end HTProof.Graph

end
