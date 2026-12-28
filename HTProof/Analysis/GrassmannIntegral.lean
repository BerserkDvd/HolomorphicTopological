module

public import HTProof.Analysis.Berezin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The integral of a function with values in a Grassmann algebra

Layer A of `SPEC.md`: no graph and no field appears here.

The integral is taken coefficient by coefficient in the basis of monomials. A coefficient which
is not integrable contributes zero, as for the Bochner integral.
-/

@[expose] public section

namespace HTProof

namespace Grassmann

variable {J : Type*} [LinearOrder J] [Fintype J] {X : Type*} [MeasurableSpace X]

/-- The integral of a function with values in a Grassmann algebra, coefficient by
coefficient. -/
noncomputable def integral (μ : MeasureTheory.Measure X) (f : X → Grassmann J) : Grassmann J :=
  ∑ I, (∫ x, coeff I (f x) ∂μ) • monomial I

/-- The integral of a scalar function times a constant element. -/
theorem integral_smul_const (μ : MeasureTheory.Measure X) (g : X → ℂ) (c : Grassmann J) :
    integral μ (fun x => g x • c) = (∫ x, g x ∂μ) • c := by
  simp only [integral, map_smul, smul_eq_mul, MeasureTheory.integral_mul_const, mul_smul]
  rw [← Finset.smul_sum]
  congr 1
  simp only [coeff, Module.Basis.coord_apply]
  exact monomial.sum_repr c

end Grassmann

end HTProof
