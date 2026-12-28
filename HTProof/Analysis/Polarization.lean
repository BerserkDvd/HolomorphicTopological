module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Polarization

Layer A of `SPEC.md`: no graph and no field appears here. Let `f` be a multilinear form in `n`
arguments from a vector space over a field of characteristic zero. It vanishes on the diagonal,
`f(x, …, x) = 0` for all `x`, if and only if its symmetrization vanishes,
`∑_σ f(v_σ(1), …, v_σ(n)) = 0` for all `v` (`multilinear_diagonal_iff`).
-/

@[expose] public section

namespace HTProof

variable {ι K E : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K] [AddCommGroup E]
  [Module K E] (f : MultilinearMap (RingHom.id K) (fun _ : ι => E) K)

/-- The symmetrization of a multilinear form at `v` is the coefficient of the product of all `t_i`
in the polynomial `f(∑ t_i v_i, …, ∑ t_i v_i)`. So it vanishes if the form vanishes on the
diagonal. -/
theorem sum_perm_multilinear (h : ∀ x, f (fun _ => x) = 0) (v : ι → E) :
    ∑ σ : Equiv.Perm ι, f (v ∘ σ) = 0 := by
  let P : MvPolynomial ι K :=
    ∑ r : ι → ι, MvPolynomial.monomial (∑ i, Finsupp.single (r i) 1) (f (v ∘ r))
  have hP : P = 0 := by
    refine MvPolynomial.funext fun t => (map_sum _ _ _).trans ?_
    rw [map_zero, ← h (∑ j, t j • v j), f.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [f.map_smul_univ, MvPolynomial.monomial_sum_index, map_mul, map_prod,
      MvPolynomial.eval_C, smul_eq_mul, mul_comm]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => MvPolynomial.eval_X (r i))
  have hc := congrArg (fun p => p.coeff (∑ i, Finsupp.single i 1)) hP
  simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
  refine (Fintype.sum_of_injective (fun σ : Equiv.Perm ι => ⇑σ) DFunLike.coe_injective _ _
    (fun r hr => ?_) fun σ => ?_).trans hc
  · refine ite_eq_right fun he => hr ?_
    have hs : Function.Surjective r := fun j => by
      by_contra hj
      push Not at hj
      have := DFunLike.congr_fun he j
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hj] at this
    exact ⟨Equiv.ofBijective r (Finite.surjective_iff_bijective.mp hs), rfl⟩
  · exact (ite_eq_left (Equiv.sum_comp σ fun i => Finsupp.single i 1)).symm

/-- **Polarization.** A multilinear form vanishes on the diagonal if and only if its symmetrization
vanishes. -/
theorem multilinear_diagonal_iff :
    (∀ x, f (fun _ => x) = 0) ↔ ∀ v : ι → E, ∑ σ : Equiv.Perm ι, f (v ∘ σ) = 0 := by
  refine ⟨sum_perm_multilinear f, fun h x => ?_⟩
  have hx := h fun _ => x
  simp only [Function.comp_def, Finset.sum_const, nsmul_eq_mul] at hx
  exact (mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end HTProof
