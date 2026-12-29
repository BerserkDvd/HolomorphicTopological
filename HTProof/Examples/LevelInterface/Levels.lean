module

public import HTProof.Examples.ChernSimons
public import HTProof.Examples.ChiralDefect
public import Mathlib.Algebra.Lie.Classical

/-!
# Levels, and actions of a Lie algebra on chiral fields

Layer D, for the interfaces between Chern–Simons theories of different levels in statements D8 and
D13 of `SPEC.md`. A level is a symmetric invariant bilinear form on a Lie algebra `L`
(`LevelInterface.IsLevel`), and the anomaly of chiral fields on which `L` acts by even matrices
`ρ(y)` is the form `Str(ρ(y) ρ(z))` (`superForm`). Here are examples of such actions and forms.
Those for `gl_n` are used in `GaugeInterface.lean` (statement D13) and in `SourcedLevel.lean`
(statement D21).

* Fields with the charges `w_j` (`LevelInterface.weights`, `LevelInterface.superForm_weights`).
* For `gl_n` the levels `k tr(y z) + l tr(y) tr(z)` (`LevelInterface.isLevel_matrixForm`), and `N₀`
  even and `N₁` odd fields in `ℂ^n` (`LevelInterface.flavors_lie`). The level with `k₁, l₁` minus
  the level with `k₂, l₂` is `-Str(y z)` for these fields if and only if `k₁ - k₂ = N₁ - N₀` and `l₁
  = l₂` (`LevelInterface.matrixForm_sub_iff`). For `n = 1` it is assumed that `l₁ = l₂`.
* Copies of any representation `τ` of `L` on `ℂ^n` (`LevelInterface.copies`), with the levels
  `k tr(τ(y) τ(z))` (`LevelInterface.traceLevel`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open ChernSimons (matrixForm matrixForm_apply matrixForm_symm matrixForm_invariant)
open ChiralDefect (flavors flavors_apply flavorParity superForm_flavors)
open scoped Classical

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

namespace LevelInterface

/-- **A level**: a symmetric invariant bilinear form on `L`. -/
structure IsLevel (K : LinearMap.BilinForm ℂ L) : Prop where
  symm : ∀ y z, K y z = K z y
  invariant : ∀ y z w, K ⁅y, z⁆ w = K y ⁅z, w⁆

/-- Linear combinations of levels are levels. -/
theorem IsLevel.combine {K₁ K₂ : LinearMap.BilinForm ℂ L} (h₁ : IsLevel K₁) (h₂ : IsLevel K₂)
    (s t : ℂ) : IsLevel (s • K₁ + t • K₂) where
  symm y z := by simp only [LinearMap.add_apply, LinearMap.smul_apply, h₁.symm y, h₂.symm y]
  invariant y z w := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, h₁.invariant, h₂.invariant]

end LevelInterface

section Charges

variable {κ : Type} (o : κ → Bool) (w : κ → L →ₗ[ℂ] ℂ)

/-- The action of `L` on fields with the weights `w j`. -/
def LevelInterface.weights : L →ₗ[ℂ] Matrix κ κ ℂ :=
  (Matrix.diagonalLinearMap κ ℂ ℂ) ∘ₗ LinearMap.pi w

theorem LevelInterface.weights_even (y : L) (i j : κ) (h : weights w y i j ≠ 0) : o i = o j := by
  by_contra h0
  exact h (Matrix.diagonal_apply_ne _ fun h1 => h0 (congrArg o h1))

variable [Fintype κ]

/-- The matrices of the action on fields with the charges `w j` commute. -/
theorem LevelInterface.weights_comm (y z : L) : weights w y * weights w z =
    weights w z * weights w y := by
  simp [weights, Matrix.diagonal_mul_diagonal, mul_comm]

/-- The form `Str` for fields with the charges `w j`. -/
theorem LevelInterface.superForm_weights (y z : L) :
    superForm o (weights w) y z = ∑ j, (-1) ^ (o j).toNat * (w j y * w j z) := by
  simp [superForm_apply, superTrace_apply, weights, Matrix.diagonal_mul_diagonal]

end Charges

section Flavors

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} (N₀ N₁ : ℕ)

/-- The action of `gl_n` on `N₀ + N₁` copies of `ℂ^n` preserves the parity. -/
theorem LevelInterface.flavors_even (y : Matrix n n ℂ) (i j : n × (Fin N₀ ⊕ Fin N₁))
    (h : flavors n N₀ N₁ y i j ≠ 0) : flavorParity n N₀ N₁ i = flavorParity n N₀ N₁ j := by
  by_contra h0
  exact h (Matrix.blockDiagonal_apply_ne (fun _ => y) i.1 j.1
    fun h1 => h0 (congrArg Sum.isRight h1))

variable [Fintype n]

/-- The matrices of `gl_n` on `N₀ + N₁` copies of `ℂ^n` are a representation. -/
theorem LevelInterface.flavors_lie (y z : Matrix n n ℂ) : flavors n N₀ N₁ ⁅y, z⁆ =
    flavors n N₀ N₁ y * flavors n N₀ N₁ z - flavors n N₀ N₁ z * flavors n N₀ N₁ y := by
  simp only [flavors_apply]
  rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_sub]
  rfl

section Copies

variable (τ : L →ₗ⁅ℂ⁆ Matrix n n ℂ)

/-- The action of `L` on `N₀ + N₁` copies of the representation `τ` on `ℂ^n`. -/
def LevelInterface.copies :
    L →ₗ[ℂ] Matrix (n × (Fin N₀ ⊕ Fin N₁)) (n × (Fin N₀ ⊕ Fin N₁)) ℂ :=
  flavors n N₀ N₁ ∘ₗ (τ : L →ₗ[ℂ] Matrix n n ℂ)

theorem LevelInterface.copies_even (y : L) (i j : n × (Fin N₀ ⊕ Fin N₁))
    (h : copies N₀ N₁ τ y i j ≠ 0) : flavorParity n N₀ N₁ i = flavorParity n N₀ N₁ j :=
  flavors_even N₀ N₁ (τ y) i j h

end Copies

section GeneralLinear

variable [DecidableEq n] {k₁ k₂ l₁ l₂ : ℂ}

theorem LevelInterface.isLevel_matrixForm (k l : ℂ) : IsLevel (matrixForm (n := n) k l) :=
  ⟨matrixForm_symm.eq, matrixForm_invariant⟩

variable [Nonempty n] (hl : Subsingleton n → l₁ = l₂)

include hl in
/-- For `gl_n` the condition on the levels is `k₁ - k₂ = N₁ - N₀` and `l₁ = l₂`. -/
theorem LevelInterface.matrixForm_sub_iff : matrixForm k₁ l₁ - matrixForm k₂ l₂ =
    -superForm (flavorParity n N₀ N₁) (flavors n N₀ N₁) ↔ k₁ - k₂ = N₁ - N₀ ∧ l₁ = l₂ := by
  have h3 (y z : Matrix n n ℂ) : superForm (flavorParity n N₀ N₁) (flavors n N₀ N₁) y z =
      ((N₀ : ℂ) - N₁) * (y * z).trace := superForm_flavors N₀ N₁ y z
  constructor
  · intro h
    have h4 (y z : Matrix n n ℂ) : k₁ * (y * z).trace + l₁ * (y.trace * z.trace) -
        (k₂ * (y * z).trace + l₂ * (y.trace * z.trace)) = -(((N₀ : ℂ) - N₁) * (y * z).trace) := by
      rw [← h3]
      exact LinearMap.congr_fun (LinearMap.congr_fun h y) z
    -- the matrices with one entry on the diagonal
    have h5 : l₁ = l₂ := by
      rcases subsingleton_or_nontrivial n with h6 | h6
      · exact hl h6
      · obtain ⟨i, j, hij⟩ := exists_pair_ne n
        have h7 := h4 (Matrix.single i i 1) (Matrix.single j j 1)
        rw [Matrix.single_mul_single_of_ne (h := hij), Matrix.trace_zero,
          Matrix.trace_single_eq_same, Matrix.trace_single_eq_same] at h7
        linear_combination h7
    obtain ⟨i⟩ := ‹Nonempty n›
    have h6 := h4 (Matrix.single i i 1) (Matrix.single i i 1)
    rw [Matrix.single_mul_single_same, mul_one, Matrix.trace_single_eq_same] at h6
    exact ⟨by linear_combination h6 - h5, h5⟩
  · rintro ⟨h4, rfl⟩
    refine LinearMap.ext fun y => LinearMap.ext fun z => ?_
    refine Eq.trans ?_ (congrArg Neg.neg (h3 y z)).symm
    change k₁ * (y * z).trace + l₁ * (y.trace * z.trace) -
        (k₂ * (y * z).trace + l₁ * (y.trace * z.trace)) = _
    linear_combination (y * z).trace * h4

end GeneralLinear

section SpecialLinear

variable [DecidableEq n] (τ : L →ₗ⁅ℂ⁆ Matrix n n ℂ)

/-- The level `k tr(τ(y) τ(z))` for a representation `τ` of `L` on `ℂ^n`. -/
def LevelInterface.traceLevel (k : ℂ) : LinearMap.BilinForm ℂ L :=
  (matrixForm k 0).compl₁₂ (τ : L →ₗ[ℂ] Matrix n n ℂ) τ

theorem LevelInterface.traceLevel_apply (k : ℂ) (y z : L) :
    traceLevel τ k y z = k * (τ y * τ z).trace := by
  refine (matrixForm_apply _ _).trans ?_
  rw [zero_mul, add_zero]
  rfl

theorem LevelInterface.isLevel_trace (k : ℂ) : IsLevel (traceLevel τ k) where
  symm y z := matrixForm_symm.eq (τ y) (τ z)
  invariant y z w := by
    change matrixForm k 0 (τ ⁅y, z⁆) (τ w) = matrixForm k 0 (τ y) (τ ⁅z, w⁆)
    rw [LieHom.map_lie, LieHom.map_lie, matrixForm_invariant]

end SpecialLinear

end Flavors

end HTProof.Pairing.Examples
end
