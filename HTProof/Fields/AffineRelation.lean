module

public import HTProof.Fields.Infinitesimals

/-!
# An affine relation between elements with coefficients

Layer F, for statement D5 of `SPEC.md`, section 5. Let `M` be a vector space and `R` the algebra of
the parameters. The relation `w = u + q (v - x)` between elements `x`, `u`, `v`, `w` of `M ⊗ R`
(`AffineRelation`) is preserved by sums, by the multiplication with complex numbers and by linear
maps of `M`. If the same relation holds for four parameters (`Infinitesimals.Affine`), it holds for
their products with an element of `M` (`AffineRelation.tmul`).

With this relation one proves that the vector fields and the functions on the space of the couplings
are linear to first order.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

section Relation

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- **The relation `w = u + q (v - x)`** between elements with coefficients. -/
def AffineRelation (q : R) (x u v w : M ⊗[ℂ] R) : Prop :=
  w = u + (LinearMap.mulLeft ℂ q).lTensor M (v - x)

namespace AffineRelation

variable {q : R} {x u v w x' u' v' w' : M ⊗[ℂ] R}

/-- The relation for the elements zero. -/
theorem zero : AffineRelation q (0 : M ⊗[ℂ] R) 0 0 0 := by
  rw [AffineRelation, sub_zero, map_zero, add_zero]

/-- The relation is preserved by sums. -/
theorem add (h : AffineRelation q x u v w) (h' : AffineRelation q x' u' v' w') :
    AffineRelation q (x + x') (u + u') (v + v') (w + w') := by
  rw [AffineRelation] at h h' ⊢
  rw [h, h', add_sub_add_comm, map_add]
  abel

/-- The relation is preserved by the multiplication with a complex number. -/
theorem smul (h : AffineRelation q x u v w) (z : ℂ) :
    AffineRelation q (z • x) (z • u) (z • v) (z • w) := by
  rw [AffineRelation] at h ⊢
  rw [h, smul_add, ← map_smul, smul_sub]

/-- The relation is preserved by finite sums. -/
theorem sum {β : Type*} {s : Finset β} {x u v w : β → M ⊗[ℂ] R}
    (h : ∀ i ∈ s, AffineRelation q (x i) (u i) (v i) (w i)) :
    AffineRelation q (∑ i ∈ s, x i) (∑ i ∈ s, u i) (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  rw [AffineRelation, ← Finset.sum_sub_distrib, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl h

/-- The relation for coefficients gives the relation for elementary tensors. -/
theorem tmul {J : Infinitesimals P} {a b c d : R} (h : J.Affine q a b c d) (m : M) :
    AffineRelation q (m ⊗ₜ[ℂ] a) (m ⊗ₜ[ℂ] b) (m ⊗ₜ[ℂ] c) (m ⊗ₜ[ℂ] d) := by
  rw [AffineRelation, h.value, tmul_add, ← tmul_sub, LinearMap.lTensor_tmul,
    LinearMap.mulLeft_apply]

/-- The relation is preserved by linear maps of the other factor. -/
theorem map (h : AffineRelation q x u v w) (f : M →ₗ[ℂ] N) :
    AffineRelation q (f.rTensor R x) (f.rTensor R u) (f.rTensor R v) (f.rTensor R w) := by
  have h1 (y : M ⊗[ℂ] R) : f.rTensor R ((LinearMap.mulLeft ℂ q).lTensor M y) =
      (LinearMap.mulLeft ℂ q).lTensor N (f.rTensor R y) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  rw [AffineRelation] at h ⊢
  rw [h, map_add, h1, map_sub]

end AffineRelation

end Relation

end HTProof.Pairing
end
