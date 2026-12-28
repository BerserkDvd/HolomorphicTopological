module

public import HTProof.Universal.DefectCornerVector

/-!
# Stokes with one clock fixed

Section 7, U7. The diagonal entry of the two-time current is zero,
so freezing the first time leaves its divergence unchanged.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Corner
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {m h t r s : ℕ} (d : Corner h t r s)

def kill (i : Fin m) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun j => if j = i then 0 else ContinuousLinearMap.proj j

private theorem update_deriv (i : Fin m) (L : ℝ) (x : Fin m → ℝ) :
    HasFDerivAt (fun y => update y i L) (kill i) x := by
  have he : (fun y => update y i L) = fun y => kill i y + Pi.single i L := by
    funext y j
    by_cases hj : j = i
    · subst j
      simp [kill]
    · simp [kill, hj, update_of_ne]
  rw [he]
  exact (kill i).hasFDerivAt.add_const _

def freeze (u : Times (d.m+1)) := update u d.ω d.L

theorem freeze_pos {u : Times (d.m+1)} (hu : u ∈ posTimes (d.m+1)) :
    d.freeze u ∈ posTimes (d.m+1) := by
  intro i
  by_cases hi : i = d.ω
  · simpa [freeze,hi] using d.pos
  · simpa [freeze,hi] using hu i

theorem freeze_diff (u : Times (d.m+1)) : HasFDerivAt d.freeze (kill d.ω) u :=
  update_deriv _ _ _

def frozen (e : Fin (d.m+1)) := d.vector e ∘ d.freeze

def faces (e : Fin (d.m+1)) (b : ℝ) :=
  d.frozen e ∘ Fin.insertNth (α := fun _ => ℝ) e b

def kineticDiagram := d.retest ⟨_,d.test.d⟩

def divergence := d.kineticDiagram.vector d.ω ∘ d.freeze

variable {u : Times (d.m+1)} (hu : u ∈ posTimes (d.m+1))
include hu

theorem vector_diff (e : Fin (d.m+1)) :
    DifferentiableAt ℝ (d.vector e) u :=
  (Second.diff_flow d.ω d.D d.q d.connected d.test hu e).const_mul _

theorem frozen_diff (e : Fin (d.m+1)) :
    DifferentiableAt ℝ (d.frozen e) u :=
  (d.vector_diff (d.freeze_pos hu) e).comp u (d.freeze_diff u).differentiableAt

theorem divergence_diff : DifferentiableAt ℝ d.divergence u :=
  (d.kineticDiagram.vector_diff d.ω (d.freeze_pos hu)).comp u
    (d.freeze_diff u).differentiableAt

theorem vector_div :
    (∑ e, fderiv ℝ (d.vector e) u (Pi.single e 1)) =
      d.kineticDiagram.vector d.ω u := by
  have hf (e) : fderiv ℝ (d.vector e) u =
      (-1 : ℂ)^d.positionDegree • fderiv ℝ (Second.flow d.ω d.D d.G d.q d.a e) u :=
    ((Second.diff_flow d.ω d.D d.q d.connected d.test hu e).hasFDerivAt.const_mul _).fderiv
  simp only [hf,smul_apply,smul_eq_mul,← Finset.mul_sum]
  rw [Second.integrated d.ω d.D d.q d.connected d.test hu]
  rfl

theorem frozen_div :
    (∑ e, fderiv ℝ (d.frozen e) u (Pi.single e 1)) = d.divergence u := by
  refine Eq.trans ?_ (d.vector_div (d.freeze_pos hu))
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e = d.ω
  · subst e
    rw [frozen,show d.vector d.ω = fun _ => 0 from funext d.vector_self]
    simp [Function.comp_def]
  have hk : kill d.ω (Pi.single e 1) = Pi.single e 1 := by
    funext p
    by_cases hp : p = d.ω
    · subst p
      simp [kill, Ne.symm he]
    · simp [kill, hp]
  rw [frozen,((d.vector_diff (d.freeze_pos hu) e).hasFDerivAt.comp u
    (d.freeze_diff u)).fderiv,ContinuousLinearMap.comp_apply,hk]

end HTProof.Graph.Defect.Corner
end
