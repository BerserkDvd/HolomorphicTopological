module

public import HTProof.Examples.Coefficients
public import HTProof.Examples.PoissonSigma
public import HTProof.Examples.SuperpotentialFactorization

/-!
# Walls between Landau–Ginzburg theories

Layer D, for statement D13 of `SPEC.md`, with the couplings of `SuperpotentialFactorization.lean`.
The fields `X^i` of the bulk are even, and the superpotentials are polynomials without derivatives:
`w₀(X)` for `u < 0` and `w₁(X)` for `u > 0` (`potential`). The dimension `H+T = h+t+1` of the bulk
is even. In the plane, `(H,T) = (0,2)`, these are interfaces between two-dimensional
Landau–Ginzburg theories. For `(H,T) = (1,1)` they are walls `ℂ` in `ℂ × ℝ`, and the fields on the
wall are `bc` systems (see `Superpotential.lean` for the theory of the bulk).

**Factorizations.** On the wall there are odd fields `Y^a`, with their momenta `b_a`, and the
coupling

  `∑ J_a(X) Y^a - ∑ b_a E^a(X)`   (`fermionWall`)

with polynomials `E^a` and `J_a`. The superpotentials have the coefficient `y²`, and the coupling on
the wall has the coefficient `y`. For `y² ≠ 0` this is a theory if and only if

  `w₁ - w₀ = ∑ J_a E^a` up to a constant   (`fermionWall_iff`).

Without fields on the wall this says that `w₁ - w₀` is constant. For all `w₀` and `w₁` there is the
solution `E = w₁ - w₀`, `J = 1`.

**Examples.**
* `w₀ = 0`, `w₁ = X^n`: one pair of fields on the wall with `J = X^k` and `E = X^(n-k)`, for every
  `k` (`monomialWall`).
* `w₀ = X₀^n`, `w₁ = X₁^n`: one pair of fields with `E = X₁ - X₀` (`powerWall`).
* More generally, `w₀ = w(X)` and `w₁ = w(X')` for a polynomial `w` in any number of variables: one
  pair of fields for each variable, with `E^i = X'^i - X^i` (`exists_diagonalWall`).

The free fields are the same on both sides. In the last two examples the superpotential contains
only the fields `X₀` or `X` for `u < 0`, and only `X₁` or `X'` for `u > 0`.

**Sources.** For interfaces in the plane see Khovanov–Rozansky (hep-th/0404189, section 3.3) and
Brunner–Roggenkamp (arXiv:0707.0922, section 3.3). For three-dimensional `N=2` theories, whose twist
is the case `(1,1)`, the analogous condition at a boundary is in Gadde–Gukov–Putrov
(arXiv:1306.4320, section 4.1), and Brunner–Schulz–Tabler (arXiv:1904.07258, section 6) remark that
defects involve factorizations of the difference. The factorization of `w(X') - w(X)` with the
factors `X'^i - X^i` is in Khovanov–Rozansky (math/0401268, section 4), where it represents the
identity functor.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples.LandauGinzburgWall

open Operator TensorProduct Koszul
open MvPolynomial (C X)
open Defect.Intrinsic Defect.Intrinsic.Wall
open SuperpotentialWall
open scoped Classical

section Classes

variable {β : Type} {H T : ℕ}

/-- **A polynomial in even fields, without derivatives, is a total derivative up to a constant only
if it is constant.** -/
theorem polynomial_class (w : MvPolynomial β ℂ) :
    (cotangent H T fun _ : β => false).localClass (evenPolynomial H T w) = 0 ↔ ∃ c, w = C c := by
  let G := cotangent H T fun _ : β => false
  let x : β → Jet (β ⊕ β) H := fun i => (.inl i, 0)
  have hx : ∀ j, G.odd (x j).1 = false := fun _ => rfl
  have hj : Function.Injective x := fun i j h => Sum.inl.inj (Prod.ext_iff.mp h).1
  have h1 (Q : MvPolynomial β ℂ) : evenPolynomial H T Q = centralEval (Coefficients.jets G.odd x)
      (Coefficients.jets_commute hx) Q := rfl
  constructor
  · intro h0
    let Q := w - C (MvPolynomial.constantCoeff w)
    have h2 : G.localClass (evenPolynomial H T Q) = 0 := by
      rw [map_sub, map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        PairingData.localClass_scalar, sub_zero]
      exact h0
    have h3 := (Coefficients.class_underived G (fixed_centralEval _ _
      (Coefficients.underived G.odd H) (fun j => (Coefficients.underived_jet G.odd _ _).trans
        (ite_eq_left rfl)) Q) (by
        have h4 : (constant G.odd H).comp (evenPolynomial H T) = MvPolynomial.aeval (0 : β → ℂ) :=
          MvPolynomial.algHom_ext fun j => by
            rw [AlgHom.comp_apply, evenPolynomial, centralEval_X, MvPolynomial.aeval_X]
            exact constant_jet _ _ _
        refine (DFunLike.congr_fun h4 Q).trans ?_
        simp [Q, MvPolynomial.aeval_zero])).mp h2
    have h5 := congrArg (Coefficients.toPolynomial hx) h3
    rw [Coefficients.toPolynomial_central hx hj, map_zero] at h5
    exact ⟨_, sub_eq_zero.mp h5⟩
  · rintro ⟨c, rfl⟩
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, PairingData.localClass_scalar]

/-- A polynomial in even fields is even. -/
theorem polynomial_parity {k : ℕ} (hk : Even k) (w : MvPolynomial β ℂ) :
    Homogeneous (cotangentOdd H T fun _ : β => false) k (evenPolynomial H T w) :=
  (Poisson.even_homogeneous w).congr (by rw [pow_zero, hk.neg_one_pow])

end Classes

section Couplings

variable {β δ : Type} [Fintype β] {h t : ℕ} (hp : Odd (h+t)) {R : Type} [Ring R] [Algebra ℂ R]
  {P : Parameters R} {y : R} (hy : y ∈ P.ideal) (hy' : P.parity y = y)

/-- The dimension of the bulk is even. -/
theorem even_bulk (hp : Odd (h+t)) : Even (h+0+(t+1)) := hp.add_one

/-- **The superpotential** `w(X) ⊗ y²` as a coupling of the bulk, for a polynomial `w` in even
fields `X^i`. -/
def potential (w : MvPolynomial β ℂ) :
    (bulkFields h t fun _ : β => false).SpaceAt P (h+0+(t+1)) :=
  squareCoupling hy hy' (polynomial_parity (even_bulk hp) w)

variable [Fintype δ] (E J : δ → MvPolynomial β ℂ)

/-- The density `∑ J_a(X) Y^a - ∑ b_a E^a(X)` on the wall, for polynomials `E^a` and `J_a` and odd
fields `Y^a`. -/
def fermionData : DefectData (bulkFields h t fun _ : β => false) (fun _ : δ => true)
    (Set.range Sum.inl) :=
  factorization (E := fun a => evenPolynomial _ _ (E a)) (J := fun a => evenPolynomial _ _ (J a))
    (fun a => Poisson.even_base (E a)) (fun a => Poisson.even_base (J a))
      (fun a => polynomial_parity even_two (E a)) fun a => polynomial_parity hp.add_one (J a)

/-- **The coupling on the wall for a factorization in polynomials**,
`(∑ J_a(X) Y^a - ∑ b_a E^a(X)) ⊗ y`, with odd fields `Y^a`, their momenta `b_a` and the restrictions
of the fields `X^i` to the wall. -/
def fermionWall : FiniteCoupling (bulkFields h t fun _ : β => false)
    (cotangent h t fun _ : δ => true) P :=
  wallCoupling hy hy' ((fermionData hp E J).density_parity hp.pos)

/-- **Factorizations of the difference of two superpotentials.** The superpotentials `w₀(X)` for
`u < 0` and `w₁(X)` for `u > 0` and the coupling `∑ J_a(X) Y^a - ∑ b_a E^a(X)` on the wall define a
theory if and only if `w₁ - w₀ = ∑ J_a E^a` up to a constant, or `y² = 0`. -/
theorem fermionWall_iff (w₀ w₁ : MvPolynomial β ℂ) :
    Wall.IsTheory (potential hp hy hy' w₀) (potential hp hy hy' w₁) (fermionWall hp hy hy' E J) ↔
      y * y = 0 ∨ ∃ c, w₁ - w₀ = ∑ a, J a * E a + C c := by
  refine (factorization_square_iff _ _ _ _ (Poisson.even_base w₀) (Poisson.even_base w₁)
    (polynomial_parity (even_bulk hp) w₀) (polynomial_parity (even_bulk hp) w₁) hp.pos hy
      hy').trans (or_congr_right ?_)
  have h1 : (-1 : ℂ)^(h + t + (true : Bool).toNat) = 1 := hp.add_one.neg_one_pow
  have h2 : evenPolynomial (h+0) (t+1) w₁ - evenPolynomial (h+0) (t+1) w₀ -
      ∑ a, (-1 : ℂ)^(h + t + (true : Bool).toNat) •
        (evenPolynomial (h+0) (t+1) (J a) * evenPolynomial (h+0) (t+1) (E a)) =
      evenPolynomial (h+0) (t+1) (w₁ - w₀ - ∑ a, J a * E a) := by
    simp only [h1, one_smul, map_sub, map_sum, map_mul]
  rw [h2, polynomial_class]
  exact exists_congr fun c => by rw [sub_eq_iff_eq_add, add_comm]

end Couplings

section Examples

variable {h t : ℕ} (hp : Odd (h+t)) {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {y : R}
  (hy : y ∈ P.ideal) (hy' : P.parity y = y)

/-- **A wall between the superpotentials `0` and `X^n`** for every factorization
`X^n = X^k X^(n-k)`. There is one pair of odd fields `Y` and `b` on the wall, with the coupling
`X^k Y - b X^(n-k)`. -/
theorem monomialWall {k n : ℕ} (hk : k ≤ n) :
    Wall.IsTheory (potential hp hy hy' 0) (potential hp hy hy' (X () ^ n))
      (fermionWall hp hy hy' (fun _ : Unit => X () ^ (n-k)) fun _ => X () ^ k) := by
  refine (fermionWall_iff hp hy hy' _ _ _ _).mpr (.inr ⟨0, ?_⟩)
  rw [Fintype.sum_unique, ← pow_add, Nat.add_sub_cancel' hk, sub_zero, map_zero, add_zero]

/-- **A wall between the superpotentials `X₀^n` and `X₁^n`**, for two fields `X₀` and `X₁`. There is
one pair of odd fields `Y` and `b` on the wall, with the coupling
`(∑_k X₁^k X₀^(n-1-k)) Y - b (X₁ - X₀)`. -/
theorem powerWall (n : ℕ) :
    Wall.IsTheory (potential hp hy hy' (X (0 : Fin 2) ^ n)) (potential hp hy hy' (X 1 ^ n))
      (fermionWall hp hy hy' (fun _ : Unit => X 1 - X 0)
        fun _ => ∑ k ∈ Finset.range n, X 1 ^ k * X 0 ^ (n-1-k)) := by
  refine (fermionWall_iff hp hy hy' _ _ _ _).mpr (.inr ⟨0, ?_⟩)
  rw [Fintype.sum_unique, geom_sum₂_mul, map_zero, add_zero]

variable {γ : Type} [Fintype γ]

omit [Fintype γ] in
/-- The difference of the values of a polynomial at two points is a combination of the differences
of the coordinates. -/
theorem exists_difference [Fintype γ] (w : MvPolynomial γ ℂ) : ∃ J : γ → MvPolynomial (γ ⊕ γ) ℂ,
    MvPolynomial.rename .inr w - MvPolynomial.rename .inl w =
      ∑ i, J i * (X (.inr i) - X (.inl i)) := by
  induction w using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨J, hJ⟩ := hp
    obtain ⟨J', hJ'⟩ := hq
    refine ⟨J + J', ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hJ, ← hJ', map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨J, hJ⟩ := hp
    refine ⟨fun j => J j * X (.inr i) + if j = i then MvPolynomial.rename .inl p else 0, ?_⟩
    have h1 : ∑ j, (J j * X (.inr i) + if j = i then MvPolynomial.rename .inl p else 0) *
        (X (.inr j) - X (.inl j)) = (∑ j, J j * (X (.inr j) - X (.inl j))) * X (.inr i) +
          MvPolynomial.rename .inl p * (X (.inr i) - X (.inl i)) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
      ring
    rw [h1, ← hJ, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X]
    ring

/-- **The same superpotential in different fields on the two sides.** Let the bulk have the fields
`X^i` and `X'^i`, with the superpotential `w(X)` for `u < 0` and `w(X')` for `u > 0`. For suitable
polynomials `J_i` the coupling `∑ J_i(X, X') Y^i - ∑ b_i (X'^i - X^i)`, with odd fields `Y^i`,
defines a theory. -/
theorem exists_diagonalWall (w : MvPolynomial γ ℂ) : ∃ J : γ → MvPolynomial (γ ⊕ γ) ℂ,
    Wall.IsTheory (potential hp hy hy' (MvPolynomial.rename .inl w))
      (potential hp hy hy' (MvPolynomial.rename .inr w))
        (fermionWall hp hy hy' (fun i => X (.inr i) - X (.inl i)) J) := by
  obtain ⟨J, hJ⟩ := exists_difference w
  exact ⟨J, (fermionWall_iff hp hy hy' _ _ _ _).mpr (.inr ⟨0, by rw [hJ, map_zero, add_zero]⟩)⟩

end Examples

end HTProof.Pairing.Examples.LandauGinzburgWall
end
