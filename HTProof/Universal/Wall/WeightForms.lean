module

public import HTProof.Analysis.FormPullback
public import HTProof.Universal.HeatMajorant
public import HTProof.Universal.Wall.LetterFunctions

/-!
# The Leibniz rule for products of functions of the positions

Layer U, for statement D13 of `SPEC.md`. The form `weightMap U b` is a test form `b` times a
function `U v` of the position of each vertex `v`. If the functions are differentiable at the
positions `x`, then its differential there is `weightDifferential U ω b` with the slopes
`ω v = spaceSlope (U v)` of the functions (`d_weightMap`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open Grassmann Graph
open scoped Classical

variable {n H T : ℕ}

theorem weightMap_eq (U : ℕ → Space H T → ℂ) (b : TestForm n H T) :
    weightMap U n b = weightTest b fun x => ∏ v : Fin n, U v (x v) := rfl

/-- The one-form of a function of the position of one vertex. -/
theorem sym_vertex (f : Space H T → ℂ) (v : Fin n) (y : Space H T) :
    (posFrame n H T).sym ((fderiv ℝ f y).comp (positionOf v)) =
      ∑ i, spaceSlope f y i • θ (toLex (v, i)) := by
  rw [Frame.sym, ← (toLex : Fin n × (Fin H ⊕ₗ Fin T) ≃ _).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single v (fun w _ hw => Finset.sum_eq_zero fun i _ => ?_) (by simp)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [posFrame, spaceSlope]
  · have h1 (z : Space H T) : (Pi.single w z : Fin n → Space H T) v = 0 :=
      Pi.single_eq_of_ne (Ne.symm hw) _
    simp [posFrame, h1]

/-- **The Leibniz rule.** -/
theorem d_weightMap {U : ℕ → Space H T → ℂ} {b : TestForm n H T} {x : Fin n → Space H T}
    (hU : ∀ v : Fin n, DifferentiableAt ℝ (U v) (x v)) (hb : Form.DiffAt b x) :
    Form.d (posFrame n H T) (weightMap U n b) x =
      weightDifferential U (fun v => spaceSlope (U v)) n b x := by
  have hP : HasFDerivAt (fun y : Fin n → Space H T => ∏ v : Fin n, U v (y v))
      (∑ v : Fin n, (∏ v' ∈ Finset.univ.erase v, U v' (x v')) •
        (fderiv ℝ (U v) (x v)).comp (positionOf v)) x :=
    HasFDerivAt.finsetProd fun v _ => (hU v).hasFDerivAt.comp x (positionOf v).hasFDerivAt
  have h1 : weightMap U n b = Form.ofFun (fun y => ∏ v : Fin n, U v (y v)) * b :=
    funext fun y => Algebra.smul_def _ _
  rw [h1, Form.d_ofFun_mul _ hP.differentiableAt hb, Form.d_ofFun_eq_sym _ hP, Frame.sym_sum,
    weightDifferential, add_comm, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
  rw [Frame.sym_smul, sym_vertex, smul_mul_assoc]

end HTProof
end
