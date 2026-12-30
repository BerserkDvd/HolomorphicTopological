module

public import HTProof.Examples.Quivers.Entries

/-!
# The trace form of a quiver

Algebra for the examples of section 8 of `SPEC.md`. The notation is that of `Traces.lean`. The trace form
`tr(ρ(y) ρ(z))` of the gauge algebra on the matter fields is a sum over the arrows. An arrow from `c` to `d` contributes

  `N_c tr(y_d z_d) + N_d tr(y_c z_c) - tr y_c tr z_d - tr z_c tr y_d`

(`pairForm`, `traceForm_eq`), where `N_c` is the number of the elements of `K c`, and `y_f = 0` for the flavour nodes.
It follows from the trace of the square, `trace_power`, by polarization. `sum_pairForm` is the sum over the labels of
two ghosts with this form as coefficient: traces of the matrices of the ghosts.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Strings Pairing Pairing.Operator
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] action action_module

variable {Γ F μ : Type} {K : Γ ⊕ F → Type} [∀ c, Fintype (K c)] [∀ c, DecidableEq (K c)] {a : Types μ (Γ ⊕ F)}

/-- **The trace form of an arrow** from `c` to `d`:
`N_c tr(y_d z_d) + N_d tr(y_c z_c) - tr y_c tr z_d - tr z_c tr y_d`. -/
def pairForm (c d : Γ ⊕ F) (y z : Gauge K) : ℂ :=
  Fintype.card (K c) * (node y d * node z d).trace + Fintype.card (K d) * (node y c * node z c).trace -
    (node y c).trace * (node z d).trace - (node z c).trace * (node y d).trace

omit [∀ c, Fintype (K c)] [∀ c, DecidableEq (K c)] in
theorem node_add (x y : Gauge K) (c : Γ ⊕ F) : node (x + y) c = node x c + node y c := (nodeLinear c).map_add x y

omit [∀ c, DecidableEq (K c)] in
theorem pairForm_add (c d : Γ ⊕ F) (x y z : Gauge K) :
    pairForm c d (x + y) z = pairForm c d x z + pairForm c d y z := by
  simp only [pairForm, node_add, Matrix.add_mul, Matrix.trace_add]
  ring

omit [∀ c, DecidableEq (K c)] in
theorem pairForm_comm (c d : Γ ⊕ F) (y z : Gauge K) : pairForm c d y z = pairForm c d z y := by
  rw [pairForm, pairForm, Matrix.trace_mul_comm (node y d), Matrix.trace_mul_comm (node y c)]
  ring

/-- A symmetric function which is additive is determined by its values on the diagonal. -/
theorem polarize {L : Type} [AddCommGroup L] {f : L → L → ℂ} (h1 : ∀ x y z, f (x + y) z = f x z + f y z)
    (h2 : ∀ y z, f y z = f z y) (y z : L) : f y z = 2⁻¹ * (f (y + z) (y + z) - f y y - f z z) := by
  rw [h1, h2 y (y + z), h2 z (y + z), h1, h1, h2 z y]
  ring

variable [Fintype Γ] [Fintype μ]

omit [Fintype Γ] in
/-- **The trace form of the matter fields** is the sum of the trace forms of the arrows. -/
theorem traceForm_eq (y z : Gauge K) : LieModule.traceForm ℂ (Gauge K) (Fields K a) y z =
    ∑ i, pairForm (a.src i) (a.tgt i) y z := by
  have h1 (x : Gauge K) : LieModule.traceForm ℂ (Gauge K) (Fields K a) x x =
      ∑ i, pairForm (a.src i) (a.tgt i) x x := by
    have h := trace_power (a := a) x 2
    rw [pow_two] at h
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, pairForm]
    simp only [pow_zero, pow_one, Matrix.trace_one, zero_add, pow_two, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_self]
    norm_num
    rw [pow_two (node x (a.tgt i))]
    ring
  rw [polarize (f := fun y z => LieModule.traceForm ℂ (Gauge K) (Fields K a) y z)
    (fun x y z => by simp only [map_add, LinearMap.add_apply]) (LieModule.traceForm_comm ℂ _ _) y z,
    polarize (f := fun y z => ∑ i, pairForm (a.src i) (a.tgt i) y z)
      (fun x y z => by simp only [pairForm_add, Finset.sum_add_distrib])
        (fun y z => Finset.sum_congr rfl fun i _ => pairForm_comm _ _ _ _) y z]
  simp only [h1]

variable {A : Type} [Ring A] [Algebra ℂ A]

omit [Fintype μ] in
/-- The sum over the labels of two ghosts for the trace of a product. -/
theorem sum_trace_mul (z₀ z₁ : Ghosts K → A) (c : Γ ⊕ F) :
    ∑ p, ∑ q, (node (gaugeBasis K p) c * node (gaugeBasis K q) c).trace • (z₀ p * z₁ q) =
      (nodeMatrix z₀ c * nodeMatrix z₁ c).trace := by
  rw [← sum_units, ← sum_units, Finset.sum_mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.trace, Matrix.trace, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun r' _ => (smul_mul_smul_comm _ _ _ _).symm

omit [Fintype μ] in
/-- The sum over the labels of one ghost for a trace. -/
theorem sum_trace (z : Ghosts K → A) (c : Γ ⊕ F) :
    ∑ p, (node (gaugeBasis K p) c).trace • z p = (nodeMatrix z c).trace := by
  rw [← sum_units, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.trace, Matrix.trace, Finset.sum_smul]
  rfl

omit [Fintype μ] in
/-- **The sum over the labels of two ghosts** for the trace form of an arrow. -/
theorem sum_pairForm (z₀ z₁ : Ghosts K → A) (c d : Γ ⊕ F) :
    ∑ p, ∑ q, pairForm c d (gaugeBasis K p) (gaugeBasis K q) • (z₀ p * z₁ q) =
      (Fintype.card (K c) : ℂ) • (nodeMatrix z₀ d * nodeMatrix z₁ d).trace +
        (Fintype.card (K d) : ℂ) • (nodeMatrix z₀ c * nodeMatrix z₁ c).trace -
          (nodeMatrix z₀ c).trace * (nodeMatrix z₁ d).trace - (nodeMatrix z₀ d).trace * (nodeMatrix z₁ c).trace := by
  rw [← sum_trace_mul, ← sum_trace_mul, ← sum_trace, ← sum_trace, ← sum_trace, ← sum_trace, Finset.sum_mul_sum,
    Finset.sum_mul_sum, Finset.smul_sum, Finset.smul_sum]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [pairForm, smul_mul_smul_comm, smul_mul_smul_comm]
  module

end HTProof.Uniform.Quiver
end
