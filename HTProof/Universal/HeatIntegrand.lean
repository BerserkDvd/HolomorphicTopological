module

public import HTProof.Universal.SingleVertex

/-!
# The integrand of an amplitude at fixed times and positions

Layer U, for statement U8 of `SPEC.md`. The top coefficient in the differentials of the Schwinger
times (`Graph.heatTop`) is the integral over the positions of `Graph.heatPosition`.
`Graph.markedHeatPosition` is the same for the coefficient in which the differential of one time is
left out. It belongs to a face of the box of times.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

open MeasureTheory Filter Topology
open scoped Classical

variable {s a H T : ℕ} (G : Graph s a)

open Grassmann

variable (x : Fin s → Space H T) {t : Fin a → ℝ}

def heatEval (t : Fin a → ℝ) : Grassmann (PosDir s H T) →ₗ[ℂ] ℂ :=
  (Grassmann.coeff Finset.univ ∘ₗ fibreMap s a H T).comp
    ((LinearMap.mulRight ℂ (G.lift.anchoredForm 0 0 (x,t))).comp posEmbed.toLinearMap)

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

def heatTop (t : Fin a → ℝ) := Grassmann.coeff Finset.univ (G.wD A p t)

def heatPosition (t : Fin a → ℝ) (x : Fin s → Space H T) :=
  G.lift.zFactor p (x,t) * G.heatEval x t (A x)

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

def heatTrace (n m H T : ℕ) := Grassmann.coeff Finset.univ ∘ₗ fibreMap n m H T

end HTProof.Graph

namespace HTProof.Graph

open Grassmann GraphDir
open scoped Classical

set_option maxHeartbeats 1000000

variable {s a H T : ℕ} (G : Graph s a)

def markedHeatEval (x : Fin s → Space H T) (t : Fin a → ℝ) (e : Fin a) :
    Grassmann (PosDir s H T) →ₗ[ℂ] ℂ :=
  (-1 : ℂ)^((H+T)*s) • ((Grassmann.coeff Finset.univ ∘ₗ fibreMap s a H T).comp
    ((LinearMap.mulLeft ℂ (θ (time e))).comp
      ((LinearMap.mulRight ℂ (G.lift.anchoredForm 0 0 (x,t))).comp posEmbed.toLinearMap)))

theorem markedHeatEval_apply (x : Fin s → Space H T) (t : Fin a → ℝ) (e : Fin a)
    (X : Grassmann (PosDir s H T)) :
    G.markedHeatEval x t e X =
      (-1 : ℂ)^((H+T)*s) * (Grassmann.coeff Finset.univ ∘ₗ fibreMap s a H T)
        (θ (time e) * (posEmbed X * G.lift.anchoredForm 0 0 (x,t))) := rfl

variable {k : ℕ} (A : TestForm s H T) (p : Fin k → Fin a × Fin H)

def markedHeatPosition (t : Fin a → ℝ) (e : Fin a) (x : Fin s → Space H T) : ℂ :=
  G.lift.zFactor p (x,t) * G.markedHeatEval x t e (A x)

end HTProof.Graph

end
