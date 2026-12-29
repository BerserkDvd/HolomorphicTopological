module

public import HTProof.Examples.LocalOperator
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# Traces of powers as local operators

Layer D, for the examples of statements D8 and D9 of `SPEC.md`. The bulk is a gauge theory with a
matter field `X` in the adjoint representation of `L`, and `ρ` is a representation of `L` by
matrices.

* The traces `tr ρ(X)^k` are invariant polynomials (`trace_invariant`). The reason is that a
  derivation which acts on a matrix as a commutator annihilates the traces of its powers
  (`derivation_trace`). So on a defect of even dimension without fields of its own, for example at a
  point, they define theories (`gauge_trace`).
* At a point in the theory of `gl_n`, with a topological direction in the bulk, these are the
  operators `tr X^k` (`gl_trace`). A matrix element `X^{ij}` with `i ≠ j` does not define a theory
  (`gl_entry`), and neither does `tr(c) c^{ij}` (`gl_twoForm`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Operator.PairingData Defect Defect.Oriented GaugeTheory Coefficients MvPolynomial
open TensorProduct
open scoped Classical

namespace LocalOperator

/-- The product of two linear expressions in anticommuting elements as a two-form. -/
theorem linear_mul {A α : Type*} [Ring A] [Algebra ℂ A] [Fintype α] {c : α → A}
    (hc : ∀ p q, c p * c q = (-1 : ℂ) • (c q * c p)) (l m : α → ℂ) :
    (∑ p, l p • c p) * ∑ q, m q • c q =
      (2 : ℂ)⁻¹ • ∑ p, ∑ q, (l p * m q - l q * m p) • (c p * c q) := by
  have h1 : (∑ p, l p • c p) * ∑ q, m q • c q = bilin (fun p q => l p * m q) c c := by
    simp only [bilin, Finset.sum_mul_sum, smul_mul_smul_comm]
  have h2 := bilin_swap (fun p q => l p * m q) hc
  have h3 : ∑ p, ∑ q, (l p * m q - l q * m p) • (c p * c q) =
      bilin (fun p q => l p * m q) c c - bilin (fun q p => l p * m q) c c := by
    simp only [bilin, sub_smul, Finset.sum_sub_distrib]
  rw [h1, h3]
  linear_combination (norm := module) (2 : ℂ)⁻¹ • h2

section Traces

/-- A derivation acts on matrices, entry by entry, as a derivation. -/
theorem derivation_matrix {A n : Type*} [CommRing A] [Algebra ℂ A] [Fintype n]
    (D : Derivation ℂ A A) (M N : Matrix n n A) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    Matrix.add_apply, Finset.sum_add_distrib]
  rw [add_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- If a derivation acts on a matrix as a commutator, it annihilates the traces of its powers. -/
theorem derivation_trace {A n : Type*} [CommRing A] [Algebra ℂ A] [Fintype n] [DecidableEq n]
    (D : Derivation ℂ A A) {M N : Matrix n n A} (h : M.map D = N * M - M * N) (k : ℕ) :
    D (M ^ k).trace = 0 := by
  have h1 : (M ^ k).map D = N * M ^ k - M ^ k * N := by
    induction k with
    | zero =>
      ext i j
      rw [pow_zero, mul_one, one_mul, sub_self, Matrix.map_apply, Matrix.one_apply]
      split_ifs
      · exact D.map_one_eq_zero
      · exact map_zero D
    | succ k ih =>
      rw [pow_succ, derivation_matrix, ih, h]
      noncomm_ring
  have h2 : D (M ^ k).trace = ((M ^ k).map D).trace := map_sum D _ _
  rw [h2, h1, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

attribute [local instance 100] LieRing.ofAssociativeRing

section Representation

variable {α : Type} [Fintype α] {n L : Type*} [Fintype n] [DecidableEq n] [LieRing L]
  [LieAlgebra ℂ L] (b : Module.Basis α ℂ L) (ρ : L →ₗ⁅ℂ⁆ Matrix n n ℂ)

/-- The matrix `ρ(X) = ∑ X^a ρ(b_a)` of a field `X` in the adjoint representation of `L`, for a
representation `ρ` of `L` by matrices. -/
def fieldMatrix : Matrix n n (MvPolynomial α ℂ) :=
  ∑ a, (X a : MvPolynomial α ℂ) • (ρ (b a)).map C

/-- The traces of the powers of `ρ(X)` are invariant polynomials on `L`. -/
theorem trace_invariant (k : ℕ) (a : α) : ∑ i, (∑ j, C (b.repr ⁅b a, b j⁆ i) * X j) *
    pderiv i (fieldMatrix b ρ ^ k).trace = 0 := by
  let D : Derivation ℂ (MvPolynomial α ℂ) (MvPolynomial α ℂ) :=
    mkDerivation ℂ fun i => ∑ j, C (b.repr ⁅b a, b j⁆ i) * X j
  have hD (i : α) : D (X i) = ∑ j, C (b.repr ⁅b a, b j⁆ i) * X j := mkDerivation_X _ _ _
  have h1 (j : α) (u v : n) : ∑ i, b.repr ⁅b a, b j⁆ i * ρ (b i) u v = ρ ⁅b a, b j⁆ u v := by
    conv_rhs => rw [← b.sum_repr ⁅b a, b j⁆]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h2 : (fieldMatrix b ρ).map D =
      ∑ j, (X j : MvPolynomial α ℂ) • (ρ ⁅b a, b j⁆).map C := by
    refine Matrix.ext fun u v => ?_
    simp only [fieldMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, Derivation.leibniz, hD, derivation_C, mul_zero, zero_add, ← h1, Finset.mul_sum,
      map_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h3 : (fieldMatrix b ρ).map D =
      (ρ (b a)).map C * fieldMatrix b ρ - fieldMatrix b ρ * (ρ (b a)).map C := by
    rw [h2, fieldMatrix, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LieHom.map_lie, Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
      ← Matrix.map_mul, ← Matrix.map_mul]
    exact congrArg _ (Matrix.ext fun u v => map_sub C _ _)
  have h4 := derivation_trace D h3 k
  rw [Poisson.derivation_eq] at h4
  simpa only [hD] using h4

/-- **Traces of powers.** Let the matter field `X` be in the adjoint representation of `L`, and let
`ρ` be a representation of `L` by matrices. On a defect of even dimension without fields of its own,
for example at a point, the density `tr ρ(X)^k` defines a theory for every `k`. -/
theorem gauge_trace {h t r s : ℕ} (hc : 0 < r+s)
    {W : Alg (cotangentOdd (h+r) (t+s) (parity α α)) (h+r)}
    (hW : W ∈ baseJets (h+r) (t+s) (parity α α))
    (hB : (cotangent (h+r) (t+s) (parity α α)).Consistent (density b b W)) (hp : Even (h+t))
    (k : ℕ) : Oriented.Consistent (cotangent (h+r) (t+s) (parity α α)) (density b b W)
      (restrictOp _ (GaugeTheory.polynomial (fieldMatrix b ρ ^ k).trace)) :=
  (gauge_function b b hc hW hB hp _).mpr (trace_invariant b ρ k)

end Representation

section GeneralLinear

variable {n : Type} [Fintype n] [DecidableEq n] {r s : ℕ} (hs : 1 ≤ s)

/-- For the identity of `gl_n` this is the matrix of the variables. -/
theorem fieldMatrix_general : fieldMatrix (Matrix.stdBasis ℂ n n) LieHom.id =
    Matrix.mvPolynomialX n n ℂ := by
  refine Matrix.ext fun i j => ?_
  simp [fieldMatrix, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.stdBasis_eq_single,
    Matrix.single_apply, ite_and, apply_ite]

include hs

/-- **The operators `tr X^k` of `gl_n`.** The bulk is BF theory of `gl_n` with a matter field `X` in
the adjoint representation and has a topological direction. Then `tr X^k` at a point defines a
theory for every `k`. -/
theorem gl_trace (k : ℕ) : Oriented.Consistent (h := 0) (t := 0)
    (cotangent (0+r) (0+s) (parity (n × n) (n × n)))
    (density (Matrix.stdBasis ℂ n n) (Matrix.stdBasis ℂ n n) 0)
    (restrictOp _ (GaugeTheory.polynomial (Matrix.mvPolynomialX n n ℂ ^ k).trace)) := by
  rw [← fieldMatrix_general]
  exact gauge_trace _ LieHom.id (by omega) (zero_mem _) (gauge_matter _ _ (by omega)) Even.zero k

/-- A matrix element `X^{ij}` with `i ≠ j` at a point does not define a theory in the same bulk. -/
theorem gl_entry {i j : n} (hij : i ≠ j) : ¬Oriented.Consistent (h := 0) (t := 0)
    (cotangent (0+r) (0+s) (parity (n × n) (n × n)))
    (density (Matrix.stdBasis ℂ n n) (Matrix.stdBasis ℂ n n) 0)
    (restrictOp _ (GaugeTheory.polynomial (X (i, j)))) := by
  intro h0
  have h1 := (gauge_function _ _ (by omega) (zero_mem _) (gauge_matter _ _ (by omega))
    Even.zero _).mp h0 (i, i)
  have h2 := congrArg (eval fun u : n × n => if u = (i, j) then 1 else 0) h1
  have h3 (M : Matrix n n ℂ) : (Matrix.stdBasis ℂ n n).repr M (i, j) = M i j := rfl
  simp only [pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_sum, map_mul, eval_C, eval_X, map_zero,
    h3, Matrix.stdBasis_eq_single, Ring.lie_def, Matrix.sub_apply] at h2
  simp [hij.symm] at h2

/-- The density `tr(c) c^{ij}` with `i ≠ j` at a point does not define a theory in the same bulk.
It is `½ ω(c, c)` for `ω(x, y) = tr(x) y_ij - tr(y) x_ij`, which is not a cocycle. -/
theorem gl_twoForm {i j : n} (hij : i ≠ j) : ¬Oriented.Consistent (h := 0) (t := 0)
    (cotangent (0+r) (0+s) (parity (n × n) (n × n)))
    (density (Matrix.stdBasis ℂ n n) (Matrix.stdBasis ℂ n n) 0)
    (restrictOp _ ((∑ k, ghost (k, k)) * ghost (i, j))) := by
  let l := Matrix.traceLinearMap n ℂ ℂ
  let m := Matrix.entryLinearMap ℂ ℂ i j
  let ω : LinearMap.BilinForm ℂ (Matrix n n ℂ) := LinearMap.mk₂ ℂ (fun x y => l x * m y - l y * m x)
    (fun _ _ _ => by simp only [map_add]; ring)
    (fun _ _ _ => by simp only [map_smul, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [map_add]; ring)
    (fun _ _ _ => by simp only [map_smul, smul_eq_mul]; ring)
  have hω (x y : Matrix n n ℂ) : ω x y = x.trace * y i j - y.trace * x i j := rfl
  have h1 := linear_mul (fun p q : n × n => anticommute (ghost_odd (H := 0+r) (T := 0+s)
    (β := n × n) p) (ghost_odd q)) (l ∘ Matrix.stdBasis ℂ n n) (m ∘ Matrix.stdBasis ℂ n n)
  have h2 : ∑ p, l (Matrix.stdBasis ℂ n n p) • ghost (H := 0+r) (T := 0+s) (β := n × n) p =
      ∑ k, ghost (k, k) := by
    simp [l, Fintype.sum_prod_type, Matrix.stdBasis_eq_single, Matrix.trace, Matrix.single_apply,
      ite_and, ite_smul]
  have h3 : ∑ q, m (Matrix.stdBasis ℂ n n q) • ghost (H := 0+r) (T := 0+s) (β := n × n) q =
      ghost (i, j) := by
    simp [m, Fintype.sum_prod_type, Matrix.stdBasis_eq_single, Matrix.single_apply, ite_and,
      ite_smul]
  intro h0
  rw [← h2, ← h3] at h0
  have h4 := (gauge_twoForm (ω := ω) _ _ (by omega) (zero_mem _) (gauge_matter _ _ (by omega))
    Even.zero fun x y => by rw [hω, hω]; ring).mp ((congrArg (fun O => Oriented.Consistent (h := 0)
      (t := 0) (cotangent (0+r) (0+s) (parity (n × n) (n × n))) _ (restrictOp _ O)) h1).mp h0)
        (Matrix.single i i 1) (Matrix.single i j 1) 1
  have := Nonempty.intro i
  simp [hω, Ring.lie_def, hij, hij.symm] at h4

end GeneralLinear

end Traces

end LocalOperator

end HTProof.Pairing.Examples
end
