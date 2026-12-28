module

public import HTProof.Universal.IntrinsicDiagram
public import HTProof.Universal.DefectFlux

/-!
# The upper faces and kinetic term with intrinsic propagators

Section 7, towards U8(c,d) and D3. Take the limit of the signed upper
flux minus the differential of the test. The parity uses the actual
number of integration directions. Identification with insertions on
lower faces is separate.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology
open scoped Classical

variable {h t r s : ℕ}

namespace Diagram
variable (d : Diagram h t r s)

def positionDegree := (h+t)*d.n + (r+s)*d.Dᶜ.card

def dt (e : Fin (d.m+1)) : Dir d.D (d.m+1) h t r s :=
  ⟨GraphDir.time e,fun v _ _ => (GraphDir.pos_ne_time v _ e).symm⟩

/-- Evaluate the face orientation in the same basis as the graph.
Move the outward time differential past the free position slots. -/
def faceSign (e : Fin (d.m+1)) :=
  (-1 : ℂ)^d.positionDegree * Grassmann.coeff Finset.univ
    (Grassmann.θ (d.dt e) * Grassmann.monomial (Finset.univ.erase (d.dt e)))

def upperDensity (L : ℝ) (e : Fin (d.m+1)) :=
  face (d.faceSign e) (Intrinsic.density d.D d.G d.E h t r s d.q d.a (Finset.univ.erase e)) e L

def kinetic := Intrinsic.density d.D d.G d.E h t r s d.q (Form.d (posFrame _ _ _) d.a) Finset.univ

def anomalyAt (ε L : ℝ) : ℂ :=
  (∑ e, ∫ x in timeBox d.m ε L, d.upperDensity L e x) -
    (-1 : ℂ)^d.positionDegree * regulated d.kinetic L ε

def anomaly (L : ℝ) : ℂ :=
  (∑ e, ∫ x in cube d.m L, d.upperDensity L e x) -
    (-1 : ℂ)^d.positionDegree * value d.kinetic L

variable (hc : 0 < r+s)
include hc

theorem upper_integrable {L : ℝ} (hL : 0 < L) (e : Fin (d.m+1)) :
    IntegrableOn (d.upperDensity L e) (cube d.m L) volume :=
  (test_converges d.connected d.marked d.unmarked d.allowed hc d.q d.test _).face_integrable _ e hL

theorem kinetic_converges : Converges d.kinetic :=
  test_converges d.connected d.marked d.unmarked d.allowed hc d.q d.test.d _

theorem anomaly_limit {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => d.anomalyAt ε L) (𝓝[>] 0) (𝓝 (d.anomaly L)) :=
  (tendsto_finsetSum _ (fun e _ =>
    tendsto_setIntegral_Icc_const (d.upper_integrable hc hL e))).sub
      (((d.kinetic_converges hc).limit hL).const_mul _)

end Diagram

namespace Series
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℂ N]
  (x : Series h t r s M) (p : M →ₗ[ℂ] N) (hc : 0 < r+s)

def anomalyAt (ε L : ℝ) : M := eval (fun d => d.anomalyAt ε L) x
def anomaly (L : ℝ) : M := eval (fun d => d.anomaly L) x

include hc in
theorem anomaly_limit {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (x.anomalyAt ε L)) (𝓝[>] 0) (𝓝 (p (x.anomaly L))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [anomalyAt,anomaly,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.anomaly_limit hc hL).smul tendsto_const_nhds

end Series
end HTProof.Graph.Defect.Intrinsic
end
