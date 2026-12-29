module

public import HTProof.Examples.GhostOperators
public import HTProof.Examples.PoissonSigma

/-!
# Functions at a point of a Poisson sigma model

Layer D, for the examples of statements D8 and D9 of `SPEC.md`. The bulk is a Poisson sigma model of
`PoissonSigma.lean`, with the density `F = ½ ∑ π^{ij}(X) η_i η_j + w(X)`, where `π` is an
antisymmetric matrix of polynomials, and with `H+T` even. Let the defect have even dimension and at
least two topological directions normal to it. Then `F` and `f(X)` define a theory if and only if
`π` is a Poisson bivector and `w` and `f` are Casimir functions, `{f, X^i} = 0` for all `i`
(`poisson_function`, and `poisson_plane` for a point in `ℝ^2`). For the linear bracket of a Lie
algebra these are the invariant polynomials (`poisson_invariant`, `poisson_quadratic`), for a
symplectic vector space only the constants (`poisson_symplectic`).

**Sources.** Casimir functions at a point of a Poisson sigma model are in Mnev (arXiv:1212.5751,
section 7.1). For the Poisson sigma model in two dimensions Bonechi–Zabzine (arXiv:0706.3164,
section 3.2) have an observable for every class of the Lichnerowicz–Poisson cohomology.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Operator.PairingData Defect Defect.Oriented GaugeTheory Coefficients MvPolynomial
open TensorProduct
open scoped Classical

namespace LocalOperator

section Poisson

variable {β : Type} [Fintype β] {π : β → β → MvPolynomial β ℂ} {w : MvPolynomial β ℂ}

/-- An odd derivation with the values `𝒬 X^i = ∑ η_j π^{ij}(X)` has the values
`𝒬 f(X) = ∑ η_i {f, X^i}(X)` on polynomials, where `{f, g} = ∑ π^{ij} ∂_i f ∂_j g`. -/
theorem poisson_derivation {H T : ℕ} {Q : Alg (cotangentOdd H T fun _ : β => false) H →ₗ[ℂ]
      Alg (cotangentOdd H T fun _ : β => false) H}
    (hQ : ∀ x y, Q (x * y) = Q x * y + twist _ 1 x * Q y) (h0 : ∀ z, Q (algebraMap ℂ _ z) = 0)
    (hX : ∀ i, Q (jet _ (.inl i) 0) = ∑ j, Poisson.momentum H T j * evenPolynomial H T (π i j))
    (f : MvPolynomial β ℂ) : Q (evenPolynomial H T f) =
      ∑ i, Poisson.momentum H T i * evenPolynomial H T (∑ l, π l i * pderiv l f) := by
  have h1 (i : β) : twist (cotangentOdd H T fun _ : β => false) 1 (jet _ (.inl i) (0 : Fin H → ℕ)) =
      jet _ (.inl i) 0 := by
    rw [twist_homogeneous 1 (homogeneous_jet _ _ _)]
    exact one_smul ℂ _
  have h2 (i j : β) : jet (cotangentOdd H T fun _ : β => false) (.inl i) 0 * Q (jet _ (.inl j) 0) =
      Q (jet _ (.inl j) 0) * jet _ (.inl i) 0 := by
    have h3 := Poisson.even_central (H := H) (T := T) (X i) (Q (jet _ (.inl j) 0))
    rwa [evenPolynomial, centralEval_X] at h3
  have h3 := derivation_centralEval (fun i : β => jet (cotangentOdd H T fun _ : β => false)
    (.inl i) (0 : Fin H → ℕ)) even_commute Q (twist _ 1) hQ h0 h1 h2 f
  refine h3.trans ?_
  simp only [hX, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- A sum `∑ η_i P_i(X)` is a total derivative, up to a constant, only if all `P_i` are zero. -/
theorem poisson_class {H T : ℕ} (hd : 0 < H + T) (he : Even (H + T)) {P : β → MvPolynomial β ℂ}
    (h0 : (cotangent H T fun _ : β => false).localClass
      (∑ i, Poisson.momentum H T i * evenPolynomial H T (P i)) = 0) (i : β) : P i = 0 := by
  have h1 := Poisson.partial_body h0 i
  simpa only [Poisson.partial_sum _ hd he, Poisson.partial_even_momentum, mul_zero,
    Finset.sum_const_zero, sub_zero, Poisson.body_even] using h1

variable {h t r s : ℕ}

/-- `{F, f(X)} = ∑ η_i {f, X^i}(X)` for the density `F` of the Poisson sigma model. -/
theorem poisson_charge (hc : 0 < r+s) (he : Even (h+r+(t+s))) (hπ : ∀ i j, π i j = -π j i)
    (hF : Homogeneous (cotangent (h+r) (t+s) fun _ : β => false).odd (h+r+(t+s))
      (Poisson.density (h+r) (t+s) π w)) (f : MvPolynomial β ℂ) :
    (cotangent (h+r) (t+s) fun _ : β => false).evolution
      ((cotangent (h+r) (t+s) fun _ : β => false).fieldVariation (Poisson.density (h+r) (t+s) π w))
      (PairingData.fieldVariation_parity _ (dim_pos hc) hF) (evenPolynomial (h+r) (t+s) f) =
    ∑ i, Poisson.momentum (h+r) (t+s) i * evenPolynomial (h+r) (t+s) (∑ l, π l i * pderiv l f) := by
  refine poisson_derivation (evolution_mul (cotangent (h+r) (t+s) fun _ : β => false) _ _)
    (evolution_scalar (cotangent (h+r) (t+s) fun _ : β => false) _ _) (fun i => ?_) f
  rw [evolution_jet, iterD_zero, fieldVariation, Fintype.sum_sum_type]
  simp only [zero_smul, Finset.sum_const_zero, zero_add, ite_smul, one_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact Poisson.euler_momentum (dim_pos hc) he hπ i

variable (hs : 2 ≤ s) (hp : Even (h+t)) (he : Even (h+r+(t+s)))

include hs hp he

/-- **Functions in Poisson sigma models.** Let `H+T` be even and `π` an antisymmetric matrix of
polynomials. Let the defect have even dimension, for example zero, no fields of its own, and at
least two topological directions normal to it. The density `½ ∑ π^{ij}(X) η_i η_j + w(X)` in the
bulk and the density `f(X)` on the defect define a theory if and only if `π` satisfies the Jacobi
identity and `w` and `f` are Casimir functions. -/
theorem poisson_function (hπ : ∀ i j, π i j = -π j i) (f : MvPolynomial β ℂ) :
    Oriented.Consistent (cotangent (h+r) (t+s) fun _ : β => false)
        (Poisson.density (h+r) (t+s) π w) (restrictOp _ (evenPolynomial (h+r) (t+s) f)) ↔
      ((∀ i j k, ∑ l, (π l i * pderiv l (π j k) + π l j * pderiv l (π k i) +
        π l k * pderiv l (π i j)) = 0) ∧ ∀ i, ∑ l, π l i * pderiv l w = 0) ∧
      ∀ i, ∑ l, π l i * pderiv l f = 0 := by
  have hc : 0 < r+s := by omega
  rw [← poissonSigma_iff (by omega) he hπ]
  have key (hB : (cotangent (h+r) (t+s) fun _ : β => false).Consistent
      (Poisson.density (h+r) (t+s) π w)) : Oriented.Consistent
        (cotangent (h+r) (t+s) fun _ : β => false) (Poisson.density (h+r) (t+s) π w)
          (restrictOp _ (evenPolynomial (h+r) (t+s) f)) ↔ ∀ i, ∑ l, π l i * pderiv l f = 0 := by
    have hO : Homogeneous (cotangent (h+r) (t+s) fun _ : β => false).odd (h+t)
        (evenPolynomial (h+r) (t+s) f) :=
      (Poisson.even_homogeneous f).congr (by rw [pow_zero, hp.neg_one_pow])
    rw [consistent_iff hc hB.compatible hB.homogeneous (restrictOp_homogeneous _ hO) (.inl hs),
      and_iff_right hB, bulkCharge_restrict, poisson_charge hc he hπ hB.homogeneous]
    refine ⟨fun h0 => poisson_class (dim_pos hc) he (class_bulk h0), fun h0 => ?_⟩
    simp only [h0, map_zero, mul_zero, Finset.sum_const_zero]
  exact ⟨fun h0 => ⟨h0.bulk, (key h0.bulk).mp h0⟩, fun h0 => (key h0.1).mpr h0.2⟩

omit hs hp he in
/-- The criterion of `poisson_function` for the Poisson sigma model on `ℝ^2` and a function `f(X)`
at a point: `π` satisfies the Jacobi identity, and `w` and `f` are Casimir functions. -/
theorem poisson_plane (hπ : ∀ i j, π i j = -π j i) (f : MvPolynomial β ℂ) :
    Oriented.Consistent (h := 0) (t := 0) (r := 0) (s := 2) (cotangent 0 2 fun _ : β => false)
        (Poisson.density 0 2 π w) (restrictOp (h := 0) (t := 0) (r := 0) (s := 2)
          (cotangent 0 2 fun _ : β => false) (evenPolynomial 0 2 f)) ↔
      ((∀ i j k, ∑ l, (π l i * pderiv l (π j k) + π l j * pderiv l (π k i) +
        π l k * pderiv l (π i j)) = 0) ∧ ∀ i, ∑ l, π l i * pderiv l w = 0) ∧
      ∀ i, ∑ l, π l i * pderiv l f = 0 :=
  poisson_function le_rfl Even.zero (by decide) hπ f

/-- **Functions on a symplectic vector space.** Let the dimensions be as in `poisson_function`. For
a constant bracket `{X_i, X_j} = m_ij` with an antisymmetric invertible matrix `m` the density
`f(X)` defines a theory if and only if `f` is constant. -/
theorem poisson_symplectic [DecidableEq β] {m : β → β → ℂ} (hm : ∀ i j, m i j = -m j i)
    (hd : (Matrix.of m).det ≠ 0) (f : MvPolynomial β ℂ) :
    Oriented.Consistent (cotangent (h+r) (t+s) fun _ : β => false)
        (Poisson.density (h+r) (t+s) (fun i j => C (m i j)) 0)
        (restrictOp _ (evenPolynomial (h+r) (t+s) f)) ↔ ∃ z, f = C z := by
  rw [poisson_function hs hp he fun i j => by rw [hm, map_neg]]
  refine ⟨fun h0 => ?_, ?_⟩
  · have h1 : Matrix.vecMul (fun l => pderiv l f) ((Matrix.of m).map C) = 0 := funext fun i =>
      (Finset.sum_congr rfl fun l _ => mul_comm _ _).trans (h0.2 i)
    have h2 := Matrix.eq_zero_of_vecMul_eq_zero (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero_iff _ (C_injective β ℂ)).mpr hd) h1
    refine ⟨f.coeff 0, MvPolynomial.ext _ _ fun u => ?_⟩
    rw [coeff_C]
    split_ifs with hu
    · rw [hu]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (Ne.symm hu)
      have h3 := congrArg (·.coeff (u - Finsupp.single i 1)) (congrFun h2 i)
      have h4 : u - Finsupp.single i 1 + Finsupp.single i 1 = u :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
      have h5 : ((u - Finsupp.single i 1 : β →₀ ℕ) i : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
      simp only [coeff_pderiv, h4, Pi.zero_apply] at h3
      exact (mul_eq_zero.mp h3).resolve_right h5
  · rintro ⟨z, rfl⟩
    exact ⟨⟨fun i j k => by simp, fun i => by simp⟩, fun i => by simp⟩

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Module.Basis β ℂ L)

/-- **Functions of the field `B` in BF theory.** Let the dimensions be as in `poisson_function`. For
the bracket `{X_i, X_j} = ⁅b_i, b_j⁆` on the dual space of a Lie algebra `L` and an invariant
potential `w` in the bulk the density `f(X)` on the defect defines a theory if and only if `f` is
invariant. -/
theorem poisson_invariant (hw : ∀ x, Poisson.coadjoint b x w = 0) (f : MvPolynomial β ℂ) :
    Oriented.Consistent (cotangent (h+r) (t+s) fun _ : β => false)
        (Poisson.density (h+r) (t+s) (fun i j => ∑ k, C (b.repr ⁅b i, b j⁆ k) * X k) w)
        (restrictOp _ (evenPolynomial (h+r) (t+s) f)) ↔ ∀ x, Poisson.coadjoint b x f = 0 := by
  have h1 (i j : β) : ∑ k, C (b.repr ⁅b i, b j⁆ k) * X k =
      -∑ k, C (b.repr ⁅b j, b i⁆ k) * (X k : MvPolynomial β ℂ) := by
    rw [← Poisson.linear_apply, ← Poisson.linear_apply, ← lie_skew, map_neg]
  have h2 (x : L) : Poisson.coadjoint b x f = ∑ l, Poisson.linear b ⁅x, b l⁆ * pderiv l f := by
    rw [Poisson.derivation_eq]
    exact Finset.sum_congr rfl fun l _ => by rw [Poisson.coadjoint, mkDerivation_X]
  have h3 (i : β) : ∑ l, (∑ k, C (b.repr ⁅b l, b i⁆ k) * X k) * pderiv l f =
      -Poisson.coadjoint b (b i) f := by
    rw [h2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [h1, Poisson.linear_apply, neg_mul]
  have hB := (poissonSigma_iff (H := h+r) (T := t+s) (by omega) he h1).mp
    (poissonSigma_lie b (by omega) he hw)
  rw [poisson_function hs hp he h1, and_iff_right hB]
  simp only [h3, neg_eq_zero]
  refine ⟨fun h0 x => ?_, fun h0 i => h0 _⟩
  induction x using basis_induction b with
  | zero => simp [h2]
  | add x y hx hy =>
    rw [h2] at hx hy ⊢
    simp only [add_lie, map_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul z x hx =>
    rw [h2] at hx ⊢
    simp only [smul_lie, map_smul, smul_mul_assoc, ← Finset.smul_sum, hx, smul_zero]
  | basis i => exact h0 i

/-- **The quadratic Casimir function** of a nondegenerate invariant form, times any number, defines
a theory as a density on the defect in BF theory with a cosmological term. The dimensions are as
in `poisson_function`. -/
theorem poisson_quadratic {B : LinearMap.BilinForm ℂ L} (hB : B.Nondegenerate)
    (hi : B.lieInvariant L) (k k' : ℂ) :
    Oriented.Consistent (cotangent (h+r) (t+s) fun _ : β => false)
      (Poisson.density (h+r) (t+s) (fun i j => ∑ k, C (b.repr ⁅b i, b j⁆ k) * X k)
        (k • Poisson.casimir b hB))
      (restrictOp _ (evenPolynomial (h+r) (t+s) (k' • Poisson.casimir b hB))) := by
  have h1 (k : ℂ) (x : L) : Poisson.coadjoint b x (k • Poisson.casimir b hB) = 0 := by
    rw [Derivation.map_smul, Poisson.coadjoint_casimir b hB hi, smul_zero]
  exact (poisson_invariant hs hp he b (h1 k) _).mpr (h1 k')

end Lie

end Poisson

end LocalOperator

end HTProof.Pairing.Examples
end
