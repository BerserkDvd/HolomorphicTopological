module

public import HTProof.Analysis.FormCalculus
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# The differential of a form times a closed form

Layer A of `SPEC.md`: no graph and no field appears here.

A generator of a Grassmann algebra passes an element at the cost of the grade involution
(`Grassmann.θ_mul`). Hence `d(A P) = (dA) P` when `P` is closed (`Form.d_mul_of_closed`), with
no assumption on the degree of `A`.
-/

@[expose] public section

namespace HTProof

namespace Grassmann

variable {J : Type*}

/-- The grade involution: the algebra map which changes the sign of every generator. -/
noncomputable def involute : Grassmann J →ₐ[ℂ] Grassmann J :=
  CliffordAlgebra.involute

/-- A vector passes an element at the cost of the grade involution. -/
theorem ι_mul (v : J → ℂ) (a : Grassmann J) :
    ExteriorAlgebra.ι ℂ v * a = involute a * ExteriorAlgebra.ι ℂ v := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes r _).symm
  | ι w =>
    have h : involute (ExteriorAlgebra.ι ℂ w) = -ExteriorAlgebra.ι ℂ w :=
      CliffordAlgebra.involute_ι w
    rw [h, neg_mul]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w)
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, map_mul]
  | add a b ha hb => rw [mul_add, ha, hb, map_add, add_mul]

/-- A generator passes an element at the cost of the grade involution. -/
theorem θ_mul [LinearOrder J] (j : J) (a : Grassmann J) : θ j * a = involute a * θ j :=
  ι_mul _ a

end Grassmann

namespace Form

variable {E J : Type*} [LinearOrder J] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of a form times a closed form: `d(A P) = (dA) P`. -/
theorem d_mul_of_closed (F : Frame E J) {A P : Form E J} {x : E} (hA : DiffAt A x)
    (hP : DiffAt P x) (hclosed : d F P x = 0) : d F (A * P) x = d F A x * P x := by
  have h2 : ∑ j, Grassmann.θ j * (A x * mapCoeff (F.deriv j) P x)
      = Grassmann.involute (A x) * d F P x := by
    simp only [d, dOn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, Grassmann.θ_mul, mul_assoc]
  simp only [d, dOn, mapCoeff_deriv_mul F _ hA hP, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul]
  rw [h2, hclosed, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end Form

end HTProof
