module

public import HTProof.Universal.IntrinsicDiagram
public import HTProof.Universal.DefectFlux

/-!
# The anomaly of a graph with bulk edges and defect edges

Layer U, for statements U8(c) and U8(d) of `SPEC.md` with a defect (section 7). Let `d` be a
connected graph with vertices in the bulk and on the defect and with defect edges, with a test form
(`Diagram`), and let the defect be smaller than the bulk. Its anomaly is the sum of the integrals
over the upper faces `t_e = L` of the box of the times, with the signs `faceSign`, minus `(-1)^N`
times the integral with the differential of the test form. Here `N` is the number of the
differentials of the positions (`positionDegree`).

With the cutoff `ε` this is `anomalyAt ε L`. For `ε → 0` it tends to `anomaly L`, the same
expression with the times in `(0,L]` (`anomaly_limit`). That it is equal to the sum over the lower
faces is proved in `IntrinsicStokes.lean`. The statements in the namespace `Series` are for finite
sums of graphs with coefficients in a vector space.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology
open scoped Classical

variable {h t r s : ℕ}

namespace Diagram
variable (d : Diagram h t r s)

/-- The number of the differentials of the positions: `h+t` for every vertex and `r+s` more for
every vertex in the bulk. -/
def positionDegree := (h+t)*d.n + (r+s)*d.Dᶜ.card

/-- The differential of the time of the edge `e`. -/
def dt (e : Fin (d.m+1)) : Dir d.D (d.m+1) h t r s :=
  ⟨GraphDir.time e,fun v _ _ => (GraphDir.pos_ne_time v _ e).symm⟩

/-- The sign of the face `t_e = L` in the boundary of the box, relative to the order of the
differentials: the sign of `dt_e` among the other differentials and `(-1)^N` for the `N`
differentials of the positions. -/
def faceSign (e : Fin (d.m+1)) :=
  (-1 : ℂ)^d.positionDegree * Grassmann.coeff Finset.univ
    (Grassmann.θ (d.dt e) * Grassmann.monomial (Finset.univ.erase (d.dt e)))

/-- The integrand on the upper face `t_e = L`, as a function of the other times: the coefficient of
their differentials, integrated over the positions, with the sign of the face. -/
def upperDensity (L : ℝ) (e : Fin (d.m+1)) :=
  face (d.faceSign e) (Intrinsic.density d.D d.G d.E h t r s d.q d.a (Finset.univ.erase e)) e L

/-- The density of the integral with the differential of the test form. -/
def kinetic := Intrinsic.density d.D d.G d.E h t r s d.q (Form.d (posFrame _ _ _) d.a) Finset.univ

/-- The anomaly at the scale `L` with the cutoff `ε`: the sum over the upper faces of the box
`[ε,L]` minus the term with the differential of the test form. -/
def anomalyAt (ε L : ℝ) : ℂ :=
  (∑ e, ∫ x in timeBox d.m ε L, d.upperDensity L e x) -
    (-1 : ℂ)^d.positionDegree * regulated d.kinetic L ε

/-- The anomaly at the scale `L`: the sum over the upper faces of the cube `(0,L]` minus the term
with the differential of the test form. -/
def anomaly (L : ℝ) : ℂ :=
  (∑ e, ∫ x in cube d.m L, d.upperDensity L e x) -
    (-1 : ℂ)^d.positionDegree * value d.kinetic L

variable (hc : 0 < r+s)
include hc

/-- The integrand on an upper face is integrable over the other times in `(0,L]`. -/
theorem upper_integrable {L : ℝ} (hL : 0 < L) (e : Fin (d.m+1)) :
    IntegrableOn (d.upperDensity L e) (cube d.m L) volume :=
  (test_converges d.connected d.marked d.unmarked d.allowed hc d.q d.test _).face_integrable _ e hL

/-- The integral with the differential of the test form converges. -/
theorem kinetic_converges : Converges d.kinetic :=
  test_converges d.connected d.marked d.unmarked d.allowed hc d.q d.test.d _

/-- **The limit `ε → 0` of the anomaly** exists, for one graph. -/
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

/-- The anomaly with the cutoff `ε` for a finite sum of graphs with coefficients in a vector
space. -/
def anomalyAt (ε L : ℝ) : M := eval (fun d => d.anomalyAt ε L) x

/-- The anomaly for a finite sum of graphs with coefficients in a vector space. -/
def anomaly (L : ℝ) : M := eval (fun d => d.anomaly L) x

include hc in
/-- **The limit `ε → 0` of the anomaly** for a finite sum of graphs, for every linear map `p` of the
coefficients to a topological vector space. -/
theorem anomaly_limit {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (x.anomalyAt ε L)) (𝓝[>] 0) (𝓝 (p (x.anomaly L))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [anomalyAt,anomaly,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.anomaly_limit hc hL).smul tendsto_const_nhds

end Series
end HTProof.Graph.Defect.Intrinsic
end
