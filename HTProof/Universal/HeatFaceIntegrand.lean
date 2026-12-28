module

public import HTProof.Universal.GraphTightTime
public import HTProof.Universal.HeatDecay

/-!
# The integrand on a face of the box of times

Layer U, for statement U8(c) of `SPEC.md`. On the face where the time of one edge is fixed, the
coefficient of the differentials of the other times is an integral over the positions, which
converges absolutely.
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

/-- A normalized marked trace before integrating positions. -/
def faceLinear (e : Fin (m+1)) : Grassmann (GraphDir n (m+1) H T) →ₗ[ℂ] ℂ :=
  (-1 : ℂ)^((H+T)*n) • ((heatTrace n (m+1) H T).comp
    (LinearMap.mulLeft ℂ (θ (time e))))

theorem faceLinear_apply (e : Fin (m+1)) (X : Grassmann (GraphDir n (m+1) H T)) :
    faceLinear (n := n) (H := H) (T := T) e X =
      (-1 : ℂ)^((H+T)*n) * heatTrace n (m+1) H T (θ (time e) * X) := by
  rfl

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

theorem markedHeatPosition_coefficient :
    coeff Finset.univ (θ e * D.wD a p t) = ∫ x, D.markedHeatPosition a p t e x := by
  cases m with
  | zero => exact e.elim0
  | succ m =>
    rw [D.wD_marked_box_integrand]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [markedHeatPosition,markedHeatEval_apply,boxIntegrand,map_smul,smul_eq_mul,
      D.testForm_eq_lift,zFactor,D.lift_anchoredEdgeMap,faceLinear_apply,heatTrace]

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
