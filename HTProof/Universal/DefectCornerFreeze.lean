module

public import HTProof.Analysis.BoxCorners
public import HTProof.Universal.DefectCollision
public import HTProof.Universal.DefectCornerVector

/-!
# Stokes' theorem on an upper face

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). On the face `{t_ω = L}` of a
`Corner` the times of the other edges vary. It is convenient to keep the time `t_ω` as a variable
which is not used. So the functions on the face are written as functions of all times `u`:
`freeze u` is the point of the face with `u_ω` replaced by `L`, and `frozen` is the flux at this
point.

The divergence of `frozen` with respect to all times is the flux through the face for the
differential of the test form, `divergence` (`frozen_div`). There is no contribution of the
direction `t_ω`, since the flux in this direction is zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Corner
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {m h t r s : ℕ} (d : Corner h t r s)

/-- The times `u` with the time of the edge `ω` replaced by `L`. -/
def freeze (u : Times (d.m+1)) := update u d.ω d.L

/-- The times `freeze u` are positive if the times `u` are. -/
theorem freeze_pos {u : Times (d.m+1)} (hu : u ∈ posTimes (d.m+1)) :
    d.freeze u ∈ posTimes (d.m+1) := by
  intro i
  by_cases hi : i = d.ω
  · simpa [freeze,hi] using d.pos
  · simpa [freeze,hi] using hu i

/-- The map `freeze` is differentiable, and its derivative sets the component of the edge `ω` to
zero. -/
theorem freeze_diff (u : Times (d.m+1)) : HasFDerivAt d.freeze (Form.kill d.ω) u :=
  Form.update_deriv _ _ _

/-- The flux in the direction of the time of the edge `e` at the point `freeze u` of the face. -/
def frozen (e : Fin (d.m+1)) := d.vector e ∘ d.freeze

/-- The restriction of `frozen` to the face where the time of the edge `e` is `b`, as a function of
the other times. -/
def faces (e : Fin (d.m+1)) (b : ℝ) :=
  d.frozen e ∘ Fin.insertNth (α := fun _ => ℝ) e b

/-- The same graph with the differential `𝐝 a` in place of the test form `a`. -/
def kineticDiagram := d.retest ⟨_,d.test.d⟩

/-- The flux through the face `{t_ω = L}` for the differential of the test form, at the point
`freeze u`. -/
def divergence := d.kineticDiagram.vector d.ω ∘ d.freeze

variable {u : Times (d.m+1)} (hu : u ∈ posTimes (d.m+1))
include hu

/-- The fluxes are differentiable at positive times. -/
theorem vector_diff (e : Fin (d.m+1)) :
    DifferentiableAt ℝ (d.vector e) u :=
  (Second.diff_flow d.ω d.D d.q d.connected d.test hu e).const_mul _

/-- The fluxes `frozen` are differentiable at positive times. -/
theorem frozen_diff (e : Fin (d.m+1)) :
    DifferentiableAt ℝ (d.frozen e) u :=
  (d.vector_diff (d.freeze_pos hu) e).comp u (d.freeze_diff u).differentiableAt

/-- The function `divergence` is differentiable at positive times. -/
theorem divergence_diff : DifferentiableAt ℝ d.divergence u :=
  (d.kineticDiagram.vector_diff d.ω (d.freeze_pos hu)).comp u
    (d.freeze_diff u).differentiableAt

/-- The divergence of the fluxes `vector` is the flux in the direction of `t_ω` for the differential
of the test form. This follows by integration over the positions. -/
theorem vector_div :
    (∑ e, fderiv ℝ (d.vector e) u (Pi.single e 1)) =
      d.kineticDiagram.vector d.ω u := by
  have hf (e) : fderiv ℝ (d.vector e) u =
      (-1 : ℂ)^d.positionDegree • fderiv ℝ (Second.flow d.ω d.D d.G d.q d.a e) u :=
    ((Second.diff_flow d.ω d.D d.q d.connected d.test hu e).hasFDerivAt.const_mul _).fderiv
  simp only [hf,smul_apply,smul_eq_mul,← Finset.mul_sum]
  rw [Second.integrated d.ω d.D d.q d.connected d.test hu]
  rfl

/-- **Stokes' theorem on the face `{t_ω = L}`**, before integration over the times: the divergence
of `frozen` is `divergence`. -/
theorem frozen_div :
    (∑ e, fderiv ℝ (d.frozen e) u (Pi.single e 1)) = d.divergence u := by
  refine Eq.trans ?_ (d.vector_div (d.freeze_pos hu))
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e = d.ω
  · subst e
    rw [frozen,show d.vector d.ω = fun _ => 0 from funext d.vector_self]
    simp [Function.comp_def]
  rw [frozen,((d.vector_diff (d.freeze_pos hu) e).hasFDerivAt.comp u
    (d.freeze_diff u)).fderiv,ContinuousLinearMap.comp_apply,Form.kill_single he]

end HTProof.Graph.Defect.Corner
end
