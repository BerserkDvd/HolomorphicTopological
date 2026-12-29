module

public import HTProof.Defect
public import HTProof.Examples.GaugeInterface

/-!
# The jump of a Chern–Simons level at chiral matter

The gauge theory of `gl_n` on `ℂ × ℝ`, with matter in any representation `V`. On the surface `u = 0`
there are `N₀` `βγ` systems and `N₁` chiral fermions in `ℂ^n`. The level is `k₀` for `u < 0` and
`k₁` for `u > 0`, in units of `ħ x²`.

* For `k₀ - k₁ = N₁ - N₀` this is a solution over every parameter algebra (`jump`).
* One chiral fermion without a jump of the level is not a theory (`fermion_needs_jump`).
-/

@[expose] public section
noncomputable section
namespace DefectExamples

open HTProof HTProof.Pairing HTProof.Pairing.Examples Operator GaugeInterface ChiralSurface
open ChernSimons (matrixForm)
open ChiralDefect (flavors flavorParity)
open LevelInterface (flavors_even)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n α β V : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype α] [Fintype β]
  [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix n n ℂ) V] [LieModule ℂ (Matrix n n ℂ) V]
  (b : Module.Basis α ℂ (Matrix n n ℂ)) (e : Module.Basis β ℂ V) (N₀ N₁ : ℕ) (k₀ k₁ : ℂ)

/-- The three couplings are a solution. -/
abbrev IsSolution {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) : Prop :=
  Defect.Interface.Solution (bulk α β 0 1) (cotangent 1 0 (flavorParity n N₀ N₁)) one_pos
    (cotangent_compatible _ _ _) P
    (gaugeCoupling b e (zero_mem _) Homogeneous.zero hx hx' (P.unit_mem hx) (P.unit_even hx')
      (matrixForm k₀ 0))
    (gaugeCoupling b e (zero_mem _) Homogeneous.zero hx hx' (P.unit_mem hx) (P.unit_even hx')
      (matrixForm k₁ 0))
    (chiralCoupling β 0 1 b (flavors n N₀ N₁) (flavors_even N₀ N₁) hx hx')

/-- **The jump cancels the anomaly**: these are solutions over all parameter algebras if and only if
`k₀ - k₁ = N₁ - N₀`. -/
theorem jump_iff : (∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R)
    (hx : x ∈ P.ideal) (hx' : P.parity x = x), IsSolution b e N₀ N₁ k₀ k₁ P hx hx') ↔
      k₀ - k₁ = N₁ - N₀ := by
  refine Iff.trans ?_ ((gaugeInterface_gl_iff b e (zero_mem _) Homogeneous.zero (by simp) N₀ N₁
    (k₀ := k₀) (k₁ := k₁) (l₀ := 0) (l₁ := 0) fun _ => rfl).trans (and_iff_left rfl))
  exact forall_congr' fun R => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun P =>
    forall_congr' fun x => forall_congr' fun hx => forall_congr' fun hx' =>
      Defect.Interface.solution_iff_theory _ _ _ _ (cotangent_compatible _ _ _) _ _ _ _

variable {b e N₀ N₁ k₀ k₁} in
/-- The solutions with a jump. -/
theorem jump (h : k₀ - k₁ = N₁ - N₀) {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R}
    (hx : x ∈ P.ideal) (hx' : P.parity x = x) : IsSolution b e N₀ N₁ k₀ k₁ P hx hx' :=
  (jump_iff b e N₀ N₁ k₀ k₁).mpr h R P x hx hx'

/-- **A chiral fermion needs a jump.** One fermion in `ℂ^n` with the same level on both sides is not
a theory for all parameters. -/
theorem fermion_needs_jump : ¬∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R)
    (hx : x ∈ P.ideal) (hx' : P.parity x = x), IsSolution b e 0 1 k₀ k₀ P hx hx' :=
  fun h => by simpa using (jump_iff b e 0 1 k₀ k₀).mp h

end DefectExamples
