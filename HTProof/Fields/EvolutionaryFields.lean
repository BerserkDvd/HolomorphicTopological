module

public import HTProof.Fields.OperatorDerivations
public import Mathlib.Tactic.NoncommRing

/-!
# Evolutionary vector fields

Layer F of `SPEC.md`, section 4.3. An evolutionary vector field is a derivation of the algebra of
local operators, even or odd, which commutes with the derivatives `∂_a`. It is given by its values
on the fields, the characteristics (`PairingData.evolution`).

* `PairingData.evolution_class`: it maps total derivatives and constants to total derivatives. So
  it acts on the interactions.
* `PairingData.evolution_total`: the total derivative `∂_z` is an evolutionary vector field.
* `PairingData.evolution_commutator`: the commutator of an even and an odd one is the evolutionary
  vector field whose characteristics are its values on the fields.
* `PairingData.evolution_combine`: it is linear in the characteristics.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open TensorProduct
open scoped Classical

namespace PairingData

section Evolution

variable {ν : Type} {H T k : ℕ} (C : PairingData ν H T) {V Q : ν → Alg C.odd H}

/-- An evolutionary vector field acts on the interactions. -/
theorem evolution_class (hV : ∀ i, Homogeneous C.odd ((C.odd i).toNat + k) (V i)) {x : Alg C.odd H}
    (hx : C.localClass x = 0) : C.localClass (C.evolution V hV x) = 0 :=
  C.localClass_detect (C.localClass ∘ₗ C.evolution V hV) (fun a y => by
    rw [LinearMap.comp_apply, ← iterD_single, C.evolution_iterD, iterD_single,
      C.localClass_derivative]) (by
    rw [LinearMap.comp_apply, ← map_one (algebraMap ℂ (Alg C.odd H)), C.evolution_scalar,
      map_zero]) hx

/-- A total derivative is an evolutionary vector field. Its characteristics are the derivatives of
the fields. -/
theorem evolution_total (z : Fin H)
    (hV : ∀ i, Homogeneous C.odd ((C.odd i).toNat + 0) ((derivatives _ H).D z (jet C.odd i 0)))
    (x : Alg C.odd H) : C.evolution (fun i => (derivatives _ H).D z (jet C.odd i 0)) hV x =
      (derivatives _ H).D z x := by
  induction x using Operator.induction with
  | c z => rw [evolution_scalar, derivative_scalar]
  | j i p => rw [evolution_jet, step, step, iterD_jet, zero_add, add_comm]
  | mul x y hx hy => rw [evolution_mul, hx, hy, twist_zero, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **The commutator** of an even and an odd evolutionary vector field is the evolutionary vector
field whose characteristics are its values on the fields. -/
theorem evolution_commutator (hV : ∀ i, Homogeneous C.odd ((C.odd i).toNat + 0) (V i))
    (hQ : ∀ i, Homogeneous C.odd ((C.odd i).toNat + 1) (Q i))
    (hW : ∀ i, Homogeneous C.odd ((C.odd i).toNat + 1)
      (C.evolution V hV (Q i) - C.evolution Q hQ (V i))) (x : Alg C.odd H) :
    C.evolution V hV (C.evolution Q hQ x) - C.evolution Q hQ (C.evolution V hV x) =
      C.evolution (fun i => C.evolution V hV (Q i) - C.evolution Q hQ (V i)) hW x := by
  induction x using Operator.induction with
  | c z => simp only [evolution_scalar, map_zero, sub_zero]
  | j i p => simp only [evolution_jet, evolution_iterD, map_sub]
  | mul x y hx hy =>
    have h1 : C.evolution V hV (twist _ 1 x) = twist _ 1 (C.evolution V hV x) := by
      rw [twist_odd _ odd_one, twist_odd _ odd_one]
      exact ((reflect_derivation _ _ _ _ x).trans (by rw [pow_zero, one_smul]; rfl)).symm
    simp only [evolution_mul, map_add, twist_zero, h1, ← hx, ← hy]
    noncomm_ring
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, map_add, ← hx, ← hy]
    abel

/-- An evolutionary vector field is linear in its characteristics. -/
theorem evolution_combine {α : Type} [Fintype α] (c : α → ℂ) (V : α → ν → Alg C.odd H)
    (hV : ∀ a i, Homogeneous C.odd ((C.odd i).toNat + k) (V a i)) (W : ν → Alg C.odd H)
    (hW : ∀ i, Homogeneous C.odd ((C.odd i).toNat + k) (W i)) (he : ∀ i, W i = ∑ a, c a • V a i)
    (x : Alg C.odd H) : C.evolution W hW x = ∑ a, c a • C.evolution (V a) (hV a) x := by
  induction x using Operator.induction with
  | c z => simp only [evolution_scalar, smul_zero, Finset.sum_const_zero]
  | j i p => simp only [evolution_jet, he, map_sum, map_smul]
  | mul x y hx hy =>
    simp only [evolution_mul, hx, hy, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]

end Evolution

end PairingData

end HTProof.Pairing.Operator
end
