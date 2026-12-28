module

public import HTProof.Analysis.CoefficientModule
public import HTProof.Analysis.PolynomialCoefficients
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Polynomials in one variable modulo a power of the variable

Layer A. For the algebras `ℂ[X]/(X^N)` (`Truncation`) this file
contains the projections from the polynomials (`truncation`) and from each other (`truncationMap`),
the representatives of degree less than `N` (`truncationLift`), and the coefficients
(`truncatedCoeff`), by which an element is determined (`truncation_ext`). A tensor with coefficients
in the polynomials is zero if it is zero modulo all powers of the variable (`truncation_separate`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open TensorProduct Polynomial CoefficientModule
open scoped Classical

/-- The algebra `ℂ[X]/(X^N)`. -/
abbrev Truncation (N : ℕ) : Type := ℂ[X] ⧸ Ideal.span {(X : ℂ[X]) ^ N}

/-- The projection from the polynomials. -/
def truncation (N : ℕ) : ℂ[X] →ₐ[ℂ] Truncation N := Ideal.Quotient.mkₐ ℂ _

/-- Every element is the class of a polynomial. -/
theorem truncation_surjective (N : ℕ) : Function.Surjective (truncation N) :=
  Ideal.Quotient.mkₐ_surjective ℂ _

/-- The projection from `ℂ[X]/(X^M)` to `ℂ[X]/(X^N)` for `N ≤ M`. -/
def truncationMap {N M : ℕ} (h : N ≤ M) : Truncation M →ₐ[ℂ] Truncation N :=
  Ideal.Quotient.factorₐ ℂ (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow X h))

/-- The projections are compatible. -/
theorem truncationMap_truncation {N M : ℕ} (h : N ≤ M) (p : ℂ[X]) :
    truncationMap h (truncation M p) = truncation N p := rfl

/-- The representative of degree less than `N` of an element of `ℂ[X]/(X^N)`. -/
def truncationLift (N : ℕ) : Truncation N →ₗ[ℂ] ℂ[X] := AdjoinRoot.modByMonicHom (monic_X_pow N)

/-- The representative has the same coefficients in degrees less than `N`. The other ones are
zero. -/
theorem truncationLift_coeff (N : ℕ) (p : ℂ[X]) (i : ℕ) :
    (truncationLift N (truncation N p)).coeff i = if i < N then p.coeff i else 0 := by
  have h1 : truncationLift N (truncation N p) = p %ₘ X ^ N :=
    AdjoinRoot.modByMonicHom_mk (monic_X_pow N) p
  have h2 := modByMonic_add_div p (X ^ N : ℂ[X])
  rw [h1]
  split_ifs with hi
  · conv_rhs => rw [← h2]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow_mul', ite_eq_right (by omega),
      add_zero]
  · refine coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (degree_modByMonic_lt p (monic_X_pow N)) ?_)
    rw [degree_X_pow]
    exact Nat.cast_le.mpr (Nat.le_of_not_lt hi)

/-- The representative is in the given class. -/
theorem truncation_lift (N : ℕ) (y : Truncation N) : truncation N (truncationLift N y) = y :=
  AdjoinRoot.mk_leftInverse (monic_X_pow N) y

/-- **The coefficient of `X^i`** of an element of `ℂ[X]/(X^N)`, which is zero for `i ≥ N`. -/
def truncatedCoeff (N i : ℕ) : Truncation N →ₗ[ℂ] ℂ := (lcoeff ℂ i).comp (truncationLift N)

/-- The coefficients of the class of a polynomial. -/
theorem truncatedCoeff_truncation (N i : ℕ) (p : ℂ[X]) :
    truncatedCoeff N i (truncation N p) = if i < N then p.coeff i else 0 :=
  truncationLift_coeff N p i

/-- The coefficients of `X^i` for `i ≥ N` are zero. -/
theorem truncatedCoeff_of_le {N i : ℕ} (h : N ≤ i) (y : Truncation N) :
    truncatedCoeff N i y = 0 := by
  obtain ⟨p, rfl⟩ := truncation_surjective N y
  rw [truncatedCoeff_truncation, ite_eq_right (by omega)]

/-- The projections do not change the coefficients. -/
theorem truncatedCoeff_map {N M i : ℕ} (h : N ≤ M) (hi : i < N) (y : Truncation M) :
    truncatedCoeff N i (truncationMap h y) = truncatedCoeff M i y := by
  obtain ⟨p, rfl⟩ := truncation_surjective M y
  rw [truncationMap_truncation, truncatedCoeff_truncation, truncatedCoeff_truncation,
    ite_eq_left hi, ite_eq_left (hi.trans_le h)]

/-- An element is determined by its coefficients. -/
theorem truncation_ext {N : ℕ} {y y' : Truncation N}
    (h : ∀ i < N, truncatedCoeff N i y = truncatedCoeff N i y') : y = y' := by
  rw [← truncation_lift N y, ← truncation_lift N y']
  refine congrArg _ (AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_))
  rcases lt_or_ge i N with hi | hi
  · exact h i hi
  · exact (truncatedCoeff_of_le hi y).trans (truncatedCoeff_of_le hi y').symm

/-- **A tensor with coefficients in the polynomials is zero if it is zero modulo all powers of the
variable.** -/
theorem truncation_separate {V : Type*} [AddCommGroup V] [Module ℂ V] {y : V ⊗[ℂ] ℂ[X]}
    (h : ∀ N, (truncation N).toLinearMap.lTensor V y = 0) : y = 0 := by
  refine tensor_polynomial_eq_zero fun i => ?_
  have h1 : (lcoeff ℂ i).restrictScalars ℂ =
      truncatedCoeff (i+1) i ∘ₗ (truncation (i+1)).toLinearMap := LinearMap.ext fun p =>
    ((truncatedCoeff_truncation (i+1) i p).trans (ite_eq_left (Nat.lt_succ_self i))).symm
  rw [h1, LinearMap.lTensor_comp_apply, h, map_zero]

end HTProof
end
