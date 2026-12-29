module

public import HTProof.Examples.SuperpotentialWall

/-!
# Factorizations of the difference of two superpotentials

Layer D, for statement D13 of `SPEC.md`, with the fields and couplings of `SuperpotentialWall.lean`.
Let `E^a` and `J_a` be operators in the jets of the fields `X^i` of the bulk, without momenta. They
can contain derivatives and odd fields. The coupling on the wall is

  `-∑ b_a E^a(X) + ∑ J_a(X) Y^a`   (`factorization`),

where `E^a` has the parity `1 + |Y^a|` and `J_a` the parity `h + t + |Y^a|`. The couplings `W₀ ⊗ x`
for `u < 0`, `W₁ ⊗ x` for `u > 0` and this one, with the parameter `y`, define a theory if and only
if

  `[W₁ - W₀] ⊗ x = [∑ (-1)^(h+t+|Y^a|) J_a E^a] ⊗ y²`

for the classes of the operators of the bulk modulo total derivatives and constants
(`factorization_iff`). For `x = y²` this says that `W₁ - W₀ = ∑ ± J_a E^a` up to a total derivative
and a constant, or that `y² = 0` (`factorization_square_iff`). This holds for all `h` and `t` with
`h+t ≥ 1`. For polynomials without derivatives see `LandauGinzburgWall.lean`.

**Sources.** Matrix factorizations were introduced by Eisenbud (see Eisenbud–Peeva, arXiv:1306.2615,
section 1). The form `∑ J_a E^a` is the Koszul factorization in Khovanov–Rozansky (math/0401268,
section 2), who credit Buchweitz, Greuel and Schreyer.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples.SuperpotentialWall

open Operator TensorProduct Koszul
open Defect.Intrinsic Defect.Intrinsic.Wall
open scoped Classical

variable {β δ : Type} [Fintype β] [Fintype δ] {h t : ℕ} {q : β → Bool} {o : δ → Bool}

section Operators

variable {E J : δ → Alg (bulkFields h t q).odd (h+0)} (hE : ∀ a, E a ∈ baseJets (h+0) (t+1) q)
  (hJ : ∀ a, J a ∈ baseJets (h+0) (t+1) q)
  (pE : ∀ a, Homogeneous (bulkFields h t q).odd ((o a).toNat + 1) (E a))
  (pJ : ∀ a, Homogeneous (bulkFields h t q).odd (h + t + (o a).toNat) (J a))

/-- **The coupling on the wall for a factorization**, `-∑ b_a E^a(X) + ∑ J_a(X) Y^a`. Here `E^a` and
`J_a` are operators of the bulk in the jets of the fields `X^i`, restricted to the wall. -/
def factorization : DefectData (bulkFields h t q) o (Set.range Sum.inl) where
  R a := restrictOp _ (cotangent h t o) (E a)
  U := ∑ a, restrictOp _ (cotangent h t o) (J a) *
    jet (wallFields h t q o).odd (.inr (.inl a)) 0
  baseR a := restrictOp_mem (hE a)
  baseU := sum_mem fun a _ => mul_mem (restrictOp_mem (hJ a)) (defectBase_field a 0)
  parityR a := restrictOp_homogeneous _ _ (pE a)
  parityU := by
    refine Homogeneous.sum _ fun a _ => ?_
    refine ((restrictOp_homogeneous _ _ (pJ a)).mul (homogeneous_jet _ _ _)).congr ?_
    change (-1 : ℂ) ^ (h + t + (o a).toNat + (o a).toNat) = _
    rw [add_assoc, pow_add, ← two_mul, pow_mul]
    norm_num

omit [Fintype β] in
/-- The density of the coupling on the wall. -/
theorem factorization_density : (factorization hE hJ pE pJ).density =
    ∑ a, restrictOp _ (cotangent h t o) (J a) *
      jet (wallFields h t q o).odd (.inr (.inl a)) 0 -
        ∑ a, jet (wallFields h t q o).odd (.inr (.inr a)) 0 *
          restrictOp _ (cotangent h t o) (E a) := by
  rw [DefectData.density, zero_add, pow_one, neg_one_smul]
  exact neg_add_eq_sub _ _

omit [Fintype β] in
theorem factorization_lowering : (factorization hE hJ pE pJ).Lowering :=
  (factorization hE hJ pE pJ).lowering_restrict fun _ => rfl

/-- `𝒬² Y^a = 0`, because `𝒬 Y^a = E^a` contains only fields of the bulk. -/
theorem factorization_closed (a : δ) : wallCharge (factorization hE hJ pE pJ)
    ((factorization hE hJ pE pJ).R a) = 0 :=
  wallCharge_restrict _ (E a)

/-- The charge of the linear terms is `∑ ± J_a E^a`, restricted to the wall. -/
theorem factorization_charge : wallCharge (factorization hE hJ pE pJ)
    (factorization hE hJ pE pJ).U = restrictOp _ (cotangent h t o)
      (∑ a, (-1 : ℂ)^(h + t + (o a).toNat) • (J a * E a)) := by
  refine (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (map_sum _ _ _).symm)
  rw [wallCharge_mul, wallCharge_restrict, zero_mul, wallCharge_field,
    twist_homogeneous 1 (restrictOp_homogeneous _ _ (pJ a)), one_mul, map_smul, map_mul,
    smul_mul_assoc]
  exact zero_add _

variable {W₀ W₁ : Alg (bulkFields h t q).odd (h+0)} (hW₀ : W₀ ∈ baseJets (h+0) (t+1) q)
  (hW₁ : W₁ ∈ baseJets (h+0) (t+1) q) (p₀ : Homogeneous (bulkFields h t q).odd (h+0+(t+1)) W₀)
  (p₁ : Homogeneous (bulkFields h t q).odd (h+0+(t+1)) W₁) (hd : 0 < h+t)
  {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {x y : R}
  (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hy : y ∈ P.ideal) (hy' : P.parity y = y)

include hW₀ hW₁ in
/-- **Factorizations define walls.** The couplings `W₀ ⊗ x` for `u < 0`, `W₁ ⊗ x` for `u > 0` and
`(-∑ b_a E^a(X) + ∑ J_a(X) Y^a) ⊗ y` on the wall define a theory if and only if
`[W₁ - W₀] ⊗ x = [∑ ± J_a E^a] ⊗ y²`, with the classes modulo total derivatives and constants. -/
theorem factorization_iff :
    Wall.IsTheory (bulkCoupling hx hx' p₀) (bulkCoupling hx hx' p₁)
      (wallCoupling hy hy' ((factorization hE hJ pE pJ).density_parity hd)) ↔
    (bulkFields h t q).localClass (W₁ - W₀) ⊗ₜ[ℂ] x = (bulkFields h t q).localClass
      (∑ a, (-1 : ℂ)^(h + t + (o a).toNat) • (J a * E a)) ⊗ₜ[ℂ] (y * y) := by
  have h1 (V : Alg (bulkFields h t q).odd (h+0)) (z : R) :
      (restrictClass (bulkFields h t q) (cotangent h t o)).rTensor R
        ((bulkFields h t q).localClass V ⊗ₜ[ℂ] z) =
          (wallFields h t q o).localClass (restrictOp _ _ V) ⊗ₜ[ℂ] z := by
    rw [LinearMap.rTensor_tmul, restrictClass_class]
  rw [isTheory_iff _ hW₀ hW₁ p₀ p₁ hd (.inr (factorization_lowering hE hJ pE pJ)) hx hx' hy hy',
    wallCharge_density _ (factorization_closed hE hJ pE pJ), factorization_charge, ← h1, ← h1]
  exact (Module.Flat.rTensor_preserves_injective_linearMap (M := R) _
    (restrictClass_injective (bulkFields h t q) (cotangent h t o))).eq_iff

include hW₀ hW₁ in
/-- **Factorizations define walls, with one parameter.** For the couplings `W₀ ⊗ y²` and `W₁ ⊗ y²`
of the bulk the condition is `W₁ - W₀ = ∑ ± J_a E^a` up to a total derivative and a constant, or
`y² = 0`. -/
theorem factorization_square_iff :
    Wall.IsTheory (squareCoupling hy hy' p₀) (squareCoupling hy hy' p₁)
      (wallCoupling hy hy' ((factorization hE hJ pE pJ).density_parity hd)) ↔ y * y = 0 ∨
    (bulkFields h t q).localClass (W₁ - W₀ -
      ∑ a, (-1 : ℂ)^(h + t + (o a).toNat) • (J a * E a)) = 0 := by
  rw [factorization_iff hE hJ pE pJ hW₀ hW₁ p₀ p₁ hd, LinearMap.map_sub _ (W₁ - W₀)]
  constructor
  · refine fun h1 => or_iff_not_imp_left.mpr fun h2 => Operator.PairingData.zero_of_tmul h2 ?_
    rw [sub_tmul, h1, sub_self]
  · rintro (h1 | h1)
    · rw [h1, tmul_zero, tmul_zero]
    · rw [sub_eq_zero.mp h1]

end Operators

end HTProof.Pairing.Examples.SuperpotentialWall
end
