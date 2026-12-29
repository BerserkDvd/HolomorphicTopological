module

public import HTProof.Fields.OddParameters

/-!
# Perturbations of first order

Layer F, for statement D5 of `SPEC.md`: the algebra of the parameters. An ideal `J` of the
parameters with `J² = 0` which is stable under the parity (`Infinitesimals`) describes perturbations
of first order. For a central element `r` consider the relation `w = u + r (v - x)` between elements
with `u - x` and `v - x` in `J` (`Infinitesimals.Affine`). It is compatible with products
(`Affine.mul`, `Affine.prod`). So a map which is a sum of products of the coefficients is linear at
first order, also over even parameters.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator TensorProduct
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- **An ideal of perturbations of first order**: it is contained in the ideal of the parameters and
stable under the parity, and all products of two of its elements are zero. -/
structure Infinitesimals (P : Parameters R) where
  /-- The ideal. -/
  ideal : Ideal R
  /-- It is contained in the ideal of the parameters. -/
  le : ideal ≤ P.ideal
  /-- It is stable under the parity. -/
  stable : ∀ x ∈ ideal, P.parity x ∈ ideal
  /-- The product of two of its elements is zero. -/
  square : ∀ x ∈ ideal, ∀ y ∈ ideal, x*y = 0

/-- The interactions of total parity `d` with coefficients in `J`. -/
abbrev Operator.PairingData.Direction {ι : Type} {H T : ℕ} (G : PairingData ι H T)
    (J : Infinitesimals P) (d : ℕ) :=
  ↥(couplings P.parity G.odd H J.ideal d)

namespace Infinitesimals

variable (J : Infinitesimals P) (r : R)

theorem mul_right {x : R} (hx : x ∈ J.ideal) (y : R) : x*y ∈ J.ideal :=
  OddExtension.right_mem _ _ P.invol P.graded J.stable x y hx

/-- The relation `w = u + r (v - x)`, where `u` and `v` are equal to `x` up to first order. -/
structure Affine (x u v w : R) : Prop where
  left : u - x ∈ J.ideal
  right : v - x ∈ J.ideal
  value : w = u + r * (v - x)

theorem const (a : R) : J.Affine r a a a a :=
  ⟨by simp,by simp,by simp⟩

variable {J r} {x u v w y a b c : R}

theorem Affine.smul (h : J.Affine r x u v w) (z : ℂ) :
    J.Affine r (z • x) (z • u) (z • v) (z • w) := by
  constructor
  · rw [← smul_sub,Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ h.left
  · rw [← smul_sub,Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ h.right
  · rw [h.value,smul_add,← smul_sub,mul_smul_comm]

theorem Affine.mul (h : J.Affine r x u v w) (h' : J.Affine r y a b c)
    (hr : ∀ z, Commute r z) : J.Affine r (x*y) (u*a) (v*b) (w*c) := by
  constructor
  · rw [show u*a-x*y = (u-x)*a+x*(a-y) by noncomm_ring]
    exact add_mem (J.mul_right h.left _) (Ideal.mul_mem_left _ _ h'.left)
  · rw [show v*b-x*y = (v-x)*b+x*(b-y) by noncomm_ring]
    exact add_mem (J.mul_right h.right _) (Ideal.mul_mem_left _ _ h'.right)
  · have h₁ : u*(b-y) = x*(b-y) := by
      apply sub_eq_zero.mp
      rw [← sub_mul]
      exact J.square _ h.left _ h'.right
    have h₂ : (v-x)*c = (v-x)*b := by
      apply sub_eq_zero.mp
      rw [← mul_sub]
      apply J.square _ h.right
      rw [h'.value,show a + r*(b-y) - b = (a-y) + r*(b-y) - (b-y) by abel]
      exact sub_mem (add_mem h'.left (Ideal.mul_mem_left _ _ h'.right)) h'.right
    rw [h.value,add_mul,mul_assoc,h₂,congrArg (u * ·) h'.value,mul_add,← mul_assoc u r,
      (hr u).eq.symm,mul_assoc r u,h₁,add_assoc,← mul_add]
    congr 2
    noncomm_ring

theorem Affine.prod {α : Type} {f g i j : α → R}
    (h : ∀ t, J.Affine r (f t) (g t) (i t) (j t)) (hr : ∀ z, Commute r z) (l : List α) :
    J.Affine r (l.map f).prod (l.map g).prod (l.map i).prod (l.map j).prod := by
  induction l with
  | nil => exact J.const r 1
  | cons t l ih => exact (h t).mul ih hr

end Infinitesimals

end HTProof.Pairing
end
