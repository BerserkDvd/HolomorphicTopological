module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Total derivatives on an algebra of operators

Layer F, statement F2. Ordered products and the local operator algebra both use this
Leibniz rule. Taking the span of the images only needs the linear maps.
-/

@[expose] public section

namespace HTProof.Pairing

variable {H : ℕ} {A : Type} [Ring A] [Algebra ℂ A]

/-- Total derivatives on the algebra of operators with constants. -/
structure Derivatives (H : ℕ) (A : Type) [Ring A] [Algebra ℂ A] where
  D : Fin H → A →ₗ[ℂ] A
  leibniz : ∀ a x y, D a (x * y) = D a x * y + x * D a y

/-- The subspace of total derivatives, before discarding constants. -/
noncomputable def outputDerivatives (d : Derivatives H A) : Submodule ℂ A :=
  ⨆ a, LinearMap.range (d.D a)

end HTProof.Pairing
