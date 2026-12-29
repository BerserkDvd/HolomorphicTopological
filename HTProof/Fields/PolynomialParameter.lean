module

public import HTProof.Analysis.PolynomialCoefficients
public import HTProof.Fields.Polarization

/-!
# A polynomial parameter

Layer F, for statement D12 of `SPEC.md`. Let `P` be a parameter algebra with the underlying
algebra `R`. `P.polynomial` is the algebra `R[ζ]` with an even variable `ζ` which is not nilpotent.
Its ideal consists of the polynomials with coefficients in the ideal of `P`. It satisfies the
conditions of `Parameters`. They are weaker than those of `SPEC.md`: the algebra need not have
finite dimension, and it need not be the sum of `ℂ` and the ideal. A morphism `f` from `P` to `Q`
and an even element `x` of `Q` define the morphism `P.specialize f x` from `P.polynomial` to `Q`
with `ζ ↦ x`.

An element with coefficients in `R[ζ]` is zero if it is zero for all nilpotent values of `ζ`
(`polynomial_separate`). So an identity which is known for couplings with nilpotent coefficients can
be proved over `R[ζ]`, and then one can put `ζ = 1`. It is enough to consider the values of `ζ`
which are sums of even parameters whose squares are zero (`squareZeroSums`,
`polynomial_separate_sums`). This is useful for an identity about the multiples `ζ B` of a coupling,
if it is known for `ζ² = 0` and can be applied to the summands of `ζ` one after the other.

For the proof one takes for `ζ` the sum of `k` even parameters whose squares are zero. The
coefficient of the product of these parameters in `ζ ^ j` is `k!` for `j = k`, and it is zero for
all other `j`. So the coefficient of `ζ ^ k` of a polynomial is a linear function of its value at
this `ζ` (`exists_coeff`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Parameters

open TensorProduct Polynomial
open AddMonoidAlgebra (coeff_smul_apply)
open Quantum (Change)

variable {R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V]

/-- **The parameters with one more even variable**, which is not nilpotent. -/
def polynomial (P : Parameters R) : Parameters R[X] where
  parity := Polynomial.mapAlgHom P.parity
  invol f := by
    ext n
    rw [coeff_mapAlgHom_apply, coeff_mapAlgHom_apply, P.invol]
  graded {p q f g} hf hg := by
    have h {d : ℕ} {f : R[X]} (hf : eigen (Polynomial.mapAlgHom P.parity) d f) (n : ℕ) :
        eigen P.parity d (f.coeff n) := by
      rw [eigen, ← coeff_mapAlgHom_apply, hf, coeff_smul_apply]
    ext n
    rw [coeff_smul_apply, coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => P.graded (h hf _) (h hg _)
  ideal :=
    { carrier := {f | ∀ n, f.coeff n ∈ P.ideal}
      add_mem' := fun hf hg n => by
        rw [coeff_add]
        exact add_mem (hf n) (hg n)
      zero_mem' := fun _ => zero_mem _
      smul_mem' := fun f g hg n => by
        rw [smul_eq_mul, coeff_mul]
        exact sum_mem fun i _ => P.ideal.mul_mem_left _ (hg _) }
  stable f hf n := by
    rw [coeff_mapAlgHom_apply]
    exact P.stable _ (hf n)
  bound := P.bound
  nil := eq_bot_iff.mpr fun f hf => by
    ext n
    exact P.nil.le (polynomial_coeff_mem_pow (fun _ h => by exact h) P.bound f hf n)
  hbar := C P.hbar
  central f := by
    ext n
    rw [coeff_C_mul, coeff_mul_C, (P.central _).eq]
  even := (map_C _).trans (congrArg C P.even)

variable {P : Parameters R} {Q : Parameters V}

/-- The inclusion of the parameters. -/
def constants (P : Parameters R) : Change P P.polynomial where
  alg := Polynomial.CAlgHom
  ideal r hr n := by
    rw [CAlgHom_apply, coeff_C]
    split_ifs
    exacts [hr, zero_mem _]
  graded _ := map_C _
  hbar := rfl

/-- **The morphism with the value `x` of the variable**, for an even element `x`. -/
def specialize (f : Change P Q) (x : V) (hx : Q.parity x = x) : Change P.polynomial Q where
  alg := Polynomial.eval₂AlgHom f.alg x fun r => (Q.commute_even hx (f.alg r)).symm
  ideal r hr := by
    rw [eval₂AlgHom_apply, eval₂_eq_sum]
    refine sum_mem fun n _ => ?_
    have h := Q.ideal.mul_mem_left (x ^ n) (f.ideal _ (hr n))
    rwa [((Q.commute_even hx _).pow_left n).eq] at h
  graded r := (hom_eval₂ r (f.alg : R →+* V) (Q.parity : V →+* V) x).trans <|
    (eval₂_congr (RingHom.ext f.graded) hx rfl).trans
      (eval₂_map (P.parity : R →+* R) (f.alg : R →+* V) x).symm
  hbar := (eval₂_C _ _).trans f.hbar

@[simp]
theorem specialize_C (f : Change P Q) (x : V) (hx : Q.parity x = x) (r : R) :
    (specialize f x hx).alg (C r) = f.alg r := eval₂_C _ _

theorem specialize_monomial (f : Change P Q) (x : V) (hx : Q.parity x = x) (n : ℕ) (r : R) :
    (specialize f x hx).alg (monomial n r) = f.alg r * x ^ n := eval₂_monomial _ _

/-- The morphism which gives the variable the value one. -/
def atOne (P : Parameters R) : Change P.polynomial P :=
  specialize (Deformation.identity P) 1 (map_one P.parity)

theorem atOne_monomial (n : ℕ) (r : R) : P.atOne.alg (monomial n r) = r :=
  (specialize_monomial _ _ _ n r).trans (by rw [one_pow, mul_one]; rfl)

/-! ### The coefficients of a polynomial and its values -/

/-- **The sums of even elements of the ideal whose squares are zero.** -/
def squareZeroSums (P : Parameters R) : AddSubmonoid R :=
  AddSubmonoid.closure {a | P.parity a = a ∧ a ∈ P.ideal ∧ a * a = 0}

/-- These sums are in the ideal. -/
theorem squareZeroSums_mem {P : Parameters R} {x : R} (hx : x ∈ P.squareZeroSums) :
    x ∈ P.ideal := by
  have h : P.squareZeroSums ≤ P.ideal.toAddSubmonoid :=
    AddSubmonoid.closure_le.mpr fun a ha => ha.2.1
  exact h hx

/-- These sums are even. -/
theorem squareZeroSums_even {P : Parameters R} {x : R} (hx : x ∈ P.squareZeroSums) :
    P.parity x = x := by
  have h : P.squareZeroSums ≤ P.evens.toSubmodule.toAddSubmonoid :=
    AddSubmonoid.closure_le.mpr fun a ha => ha.1
  exact h hx

/-- **The coefficients of a polynomial are linear functions of its values at these sums.** For each
`k` there is a value `x` of the variable, a sum of even parameters whose squares are zero, such that
the coefficient of `ζ ^ k` of a polynomial is a linear function of its value at `ζ = x`. -/
theorem exists_coeff (P : Parameters R) (k : ℕ) :
    ∃ (V : Type) (_ : Ring V) (_ : Algebra ℂ V) (Q : Parameters V) (f : Change P Q) (x : V)
      (hx : x ∈ Q.squareZeroSums) (c : V →ₗ[ℂ] R),
      ∀ r, c ((specialize f x (squareZeroSums_even hx)).alg r) = r.coeff k := by
  obtain ⟨V, _, _, Q, ⟨p⟩⟩ := Quantum.exists_polarization P (Finset.range k)
  let a : Q.evens := ∑ n ∈ Finset.range k, p.param n
  have ha : (a : V) ∈ Q.squareZeroSums := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact sum_mem fun n _ => AddSubmonoid.subset_closure
      ⟨(p.param n).prop, p.ideal n, congrArg Subtype.val (p.param_square n)⟩
  refine ⟨V, _, _, Q, p.change, a, ha, (k.factorial : ℂ)⁻¹ • p.coeff, fun r => ?_⟩
  induction r using Polynomial.induction_on' with
  | add r r' hr hr' => rw [map_add, map_add, hr, hr', coeff_add]
  | monomial j r =>
    -- the coefficient of the product of all parameters, as a function of the even parameters
    let l := p.coeff ∘ₗ LinearMap.mulLeft ℂ (p.change.alg r) ∘ₗ Q.evens.val.toLinearMap
    have h : l (a ^ j) = if j = k then j.factorial • r else 0 := by
      simpa only [Finset.prod_empty, one_mul, Finset.card_empty, zero_add, Finset.card_range] using
        map_prod_mul_sum_pow l p.param_square (fun S hS => p.coeff_apply S hS r) j ∅
          (Finset.empty_subset _)
    rw [specialize_monomial, coeff_monomial, Finsupp.single_apply]
    refine (congrArg ((k.factorial : ℂ)⁻¹ • ·) h).trans ?_
    split_ifs with hj
    · rw [hj, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
    · exact smul_zero _

/-- **An element over the polynomials is zero if it is zero for all values of the variable which are
sums of even parameters whose squares are zero.** -/
theorem polynomial_separate_sums {M : Type} [AddCommGroup M] [Module ℂ M] (P : Parameters R)
    (y : M ⊗[ℂ] R[X])
    (hy : ∀ {V : Type} [Ring V] [Algebra ℂ V] (Q : Parameters V) (f : Change P Q) (x : V)
      (hx : x ∈ Q.squareZeroSums),
        (specialize f x (squareZeroSums_even hx)).alg.toLinearMap.lTensor M y = 0) : y = 0 := by
  refine tensor_polynomial_eq_zero fun k => ?_
  obtain ⟨V, _, _, Q, f, x, hx, c, hc⟩ := exists_coeff P k
  rw [show (lcoeff R k).restrictScalars ℂ =
    c ∘ₗ (specialize f x (squareZeroSums_even hx)).alg.toLinearMap from
      LinearMap.ext fun r => (hc r).symm, LinearMap.lTensor_comp_apply, hy Q f x hx, map_zero]

/-- **An element over the polynomials is zero if it is zero for all nilpotent values of the
variable.** -/
theorem polynomial_separate {M : Type} [AddCommGroup M] [Module ℂ M] (P : Parameters R)
    (y : M ⊗[ℂ] R[X])
    (hy : ∀ {V : Type} [Ring V] [Algebra ℂ V] (Q : Parameters V) (f : Change P Q) (x : V)
      (hx : Q.parity x = x), x ∈ Q.ideal →
        (specialize f x hx).alg.toLinearMap.lTensor M y = 0) : y = 0 :=
  polynomial_separate_sums P y fun Q f x hx =>
    hy Q f x (squareZeroSums_even hx) (squareZeroSums_mem hx)

end HTProof.Pairing.Parameters
end
