module

public import HTProof.Fields.OperatorAlgebra
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Integrated densities

Layer F, statement F2. Local operators form the unital algebra `Alg`. Remove the
constant and quotient by the linear span of total derivatives to obtain the vector
space `In` of interactions. No pairing of fields is required.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

variable {ι : Type} (odd : ι → Bool) (H : ℕ)

/-- Local operators without constant term. -/
def positive : Submodule ℂ (Alg odd H) := LinearMap.ker (constant odd H).toLinearMap

/-- The local operators without constant term, the densities of interactions. The constant 1 is a
local operator too, but it is not in `Op`. -/
abbrev Op := ↥(positive odd H)

/-- Remove the vacuum term. -/
def remove : Alg odd H →ₗ[ℂ] Op odd H :=
  LinearMap.codRestrict (positive odd H)
    (LinearMap.id - (Algebra.linearMap ℂ (Alg odd H)).comp (constant odd H).toLinearMap)
    (by
      intro x
      change constant odd H (x - algebraMap ℂ _ (constant odd H x)) = 0
      rw [map_sub, AlgHom.commutes, show algebraMap ℂ ℂ = RingHom.id ℂ from rfl, RingHom.id_apply, sub_self])

variable {H}

theorem remove_val (x : Alg odd H) :
    (remove odd H x).val = x - algebraMap ℂ _ (constant odd H x) := rfl

theorem remove_positive (x : Op odd H) : remove odd H x.val = x := by
  apply Subtype.ext
  have h : constant odd H x.val = 0 := x.prop
  rw [remove_val, h, map_zero, sub_zero]

theorem remove_scalar (z : ℂ) : remove odd H (algebraMap ℂ _ z) = 0 := by
  apply Subtype.ext
  rw [remove_val, AlgHom.commutes, show algebraMap ℂ ℂ = RingHom.id ℂ from rfl, RingHom.id_apply, sub_self]
  rfl

/-- Restrict each derivative to the augmentation ideal. -/
def partialOp (a : Fin H) : Op odd H →ₗ[ℂ] Op odd H :=
  LinearMap.codRestrict (positive odd H)
    (((derivatives odd H).D a).comp (positive odd H).subtype)
    (fun x => constant_derivative odd a x.val)

theorem remove_derivative (a : Fin H) (x : Alg odd H) :
    remove odd H ((derivatives odd H).D a x) = partialOp odd a (remove odd H x) := by
  apply Subtype.ext
  change (remove odd H _).val = (derivatives odd H).D a (remove odd H x).val
  rw [remove_val, constant_derivative, map_zero, sub_zero, remove_val, map_sub,
    derivative_scalar, sub_zero]

variable (H)

def totalsOp : Submodule ℂ (Op odd H) := ⨆ a : Fin H, LinearMap.range (partialOp odd a)

/-- **The space of interactions**: the local operators without constant term modulo the total
derivatives. The class of `O` stands for the integral of `O` over space. It does not determine the
local operator `O`. -/
abbrev In := Op odd H ⧸ totalsOp odd H

def project : (Alg odd H ⧸ outputDerivatives (derivatives odd H)) →ₗ[ℂ] In odd H :=
  (outputDerivatives (derivatives odd H)).mapQ (totalsOp odd H) (remove odd H) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x,rfl⟩
    rw [Submodule.mem_comap, remove_derivative]
    exact Submodule.mem_iSup_of_mem a (show _ ∈ LinearMap.range (partialOp odd a)
      from ⟨_,rfl⟩))

variable {H}

theorem project_mk (x : Alg odd H) :
    project odd H ((outputDerivatives (derivatives odd H)).mkQ x) =
      (totalsOp odd H).mkQ (remove odd H x) := rfl

theorem project_scalar (z : ℂ) :
    project odd H ((outputDerivatives (derivatives odd H)).mkQ (algebraMap ℂ _ z)) = 0 := by
  rw [project_mk, remove_scalar, map_zero]

end HTProof.Pairing.Operator
end
