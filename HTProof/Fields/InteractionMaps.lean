module

public import HTProof.Fields.PairingData

/-!
# Maps on integrated densities

Layer F, F2. The quotient has a universal property for linear maps.
An algebra homomorphism commuting with derivatives preserves constants.
For a linear endomorphism we give the formula on classes when it kills constants.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open scoped Classical

open Operator

namespace Operator.PairingData

variable {ι M : Type} {H T : ℕ} [AddCommGroup M] [Module ℂ M] (G : PairingData ι H T)

/-- Every interaction is represented by a local operator. -/
theorem localClass_surjective : Function.Surjective G.localClass := by
  intro x
  obtain ⟨y, rfl⟩ := (totalsOp G.odd H).mkQ_surjective x
  exact ⟨y.val, congrArg (totalsOp G.odd H).mkQ (remove_positive G.odd y)⟩

/-- The universal property of integration. A linear map killing constants and
total derivatives factors uniquely through the space of interactions. -/
theorem existsUnique_liftLocalClass (L : Alg G.odd H →ₗ[ℂ] M)
    (hd : ∀ a x, L ((derivatives G.odd H).D a x) = 0) (h1 : L 1 = 0) :
    ∃! f : In G.odd H →ₗ[ℂ] M, ∀ x, f (G.localClass x) = L x := by
  let f := (totalsOp G.odd H).liftQ (L.comp (positive G.odd H).subtype) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨y, rfl⟩
    exact hd a y.val)
  have hf (x : Alg G.odd H) : f (G.localClass x) = L x := by
    change L (x - algebraMap ℂ _ (constant G.odd H x)) = _
    rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero, sub_zero]
  refine ⟨f, hf, fun g hg => LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := G.localClass_surjective y
  exact (hg x).trans (hf x).symm

end Operator.PairingData

variable {μ ν : Type} {H T : ℕ} {F : PairingData μ H T}

/-- **The map of interactions** which is induced by a homomorphism of the algebras of operators
which commutes with the total derivatives. Constants are dropped. -/
def descendAlg {odd : μ → Bool} {odd' : ν → Bool} (u : Alg odd H →ₐ[ℂ] Alg odd' H)
    (hu : ∀ a x, u ((derivatives odd H).D a x) = (derivatives odd' H).D a (u x)) :
    In odd H →ₗ[ℂ] In odd' H :=
  (totalsOp odd H).mapQ (totalsOp odd' H)
    ((remove odd' H).comp (u.toLinearMap.comp (positive odd H).subtype)) (by
      refine iSup_le fun a => ?_
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_comap]
      change remove odd' H (u ((derivatives odd H).D a x.val)) ∈ _
      rw [hu, remove_derivative]
      exact Submodule.mem_iSup_of_mem a ⟨_, rfl⟩)

theorem descendAlg_class {T' : ℕ} {G : PairingData ν H T'} (u : Alg F.odd H →ₐ[ℂ] Alg G.odd H)
    (hu : ∀ a x, u ((derivatives F.odd H).D a x) = (derivatives G.odd H).D a (u x))
    (x : Alg F.odd H) : descendAlg u hu (F.localClass x) = G.localClass (u x) := by
  change G.localClass (u (x - algebraMap ℂ _ (constant F.odd H x))) = _
  rw [map_sub, map_sub, AlgHom.commutes, G.localClass_scalar, sub_zero]

/-! ### Linear maps of interactions -/

section Descend

variable {ν : Type} {H T : ℕ} {o : ν → Bool}

/-- **The map of interactions** which is induced by a linear map of local operators which commutes
with the total derivatives. Constant terms are dropped. -/
def descendLinear (u : Alg o H →ₗ[ℂ] Alg o H)
    (hu : ∀ a x, u ((derivatives o H).D a x) = (derivatives o H).D a (u x)) : In o H →ₗ[ℂ] In o H :=
  (totalsOp o H).mapQ (totalsOp o H) ((remove o H).comp (u.comp (positive o H).subtype)) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    change remove o H (u ((derivatives o H).D a x.val)) ∈ _
    rw [hu, remove_derivative]
    exact Submodule.mem_iSup_of_mem a ⟨_, rfl⟩)

/-- The induced map on the class of an operator, if constants go to zero. -/
theorem descendLinear_class (F : PairingData ν H T) (u : Alg F.odd H →ₗ[ℂ] Alg F.odd H)
    (hu : ∀ a x, u ((derivatives F.odd H).D a x) = (derivatives F.odd H).D a (u x))
    (h0 : ∀ z, u (algebraMap ℂ _ z) = 0) (x : Alg F.odd H) :
    descendLinear u hu (F.localClass x) = F.localClass (u x) := by
  change F.localClass (u (x - algebraMap ℂ _ (constant F.odd H x))) = _
  rw [map_sub, h0, sub_zero]

end Descend

end HTProof.Pairing
end
