module

public import HTProof.Defect.Interface
public import HTProof.Fields.Solutions.BracketTest
public import HTProof.Fields.Solutions.MappedCouplings
public import HTProof.Fields.Solutions.SolutionFields

/-!
# The operations on the interactions of a defect at a solution

Layer D, for statement D5 of `SPEC.md`, section 5, for the theories of D8 and D13 in section 7. Let
`S` be a solution: a theory with a defect (`Defect.Solution`), or with an interface
(`Defect.Interface.Solution`). The couplings of the bulk are fixed, and a small coupling `n` is
added to the coupling `δ` on the defect. The vector field `n ↦ η_Y(g, δ + n)` is zero at `n = 0` and
squares to zero. So its Taylor coefficients are a differential, a bracket and further operations on
the interactions of the defect, as in the bulk.

* `S.operations hA` is this vector field, a `HomologicalField`. Its operations are `differential`,
  `bracket` and `triple`, and the identities are `HomologicalField.differential_square`,
  `bracket_skew`, `differential_bracket` and `bracket_jacobi`: the differential squares to zero, it
  is a derivation of the bracket, and the Jacobi identity holds up to the homotopy `triple`.
* `S.perturb_iff`: the couplings `g` and `δ + n` are a solution if and only if the vector field is
  zero at `n`.
* `S.pair_iff`: two infinitesimal perturbations of the coupling on the defect together give a
  solution for all parameters if and only if both are closed and their bracket is zero.
* `S.change`: the image of a solution under a change of the parameters is a solution.
* `Solution.map`: the image of a solution under a map of the fields which preserves the pairings is
  a solution, for example under new names of the fields or in a theory with more fields.

The hypothesis `hA` is that the propagator of the free theory on the defect is graded symmetric.

**Sources.** A vector field `(η, η_Y)` with square zero whose first component depends only on `g`
is an action of an `L∞` algebra in the sense of Mehta–Zambon (arXiv:1202.2607, Theorem 4.4, in
finite dimensions). If the operations on the defect depend on the order of their inputs, such
structures are the open–closed homotopy algebras of Kajiura–Stasheff (math/0410291).
-/

@[expose] public section
noncomputable section
namespace HTProof.Defect

open HTProof.Pairing Operator Operator.PairingData
open HTProof.Pairing.Defect (dim_pos)
open HTProof.Pairing.Defect.Intrinsic
open Quantum (Change transport)
open scoped TensorProduct Classical

variable {ι κ R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] {P : Parameters R}
  {Q : Parameters V} {m n : ℕ}

namespace Solution

variable {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {hd : 0 < h+t}
  {hc : 0 < r+s} {hG : G.fields.Compatible} {g : G.SpaceAt P (h+r+(t+s))} {δ : FiniteCoupling G A P}
  (S : Solution G A hd hc hG P g δ) (hA : A.fields.Compatible)

/-- **The vector field on the interactions of the defect at a solution.** The value at a small
coupling `n` is `η_Y(g, δ + n)`. -/
def operations : HomologicalField (defectTheory G A) P :=
  FiniteCoupling.homologicalField hG hA hd hc S.bulk S.defect

/-- The value is the vector field of `Defect/Theory.lean` at the perturbed coupling. -/
theorem operations_value (f : Change P Q) (n : (defectTheory G A).SpaceAt Q (h+t)) :
    (S.operations hA).value f n =
      defectEta G A hd hc Q (transport G f g) ((δ.transport f).add (.ofSmall n)) := rfl

include S hA in
/-- **The image of a solution under a change of the parameters is a solution.** -/
theorem change (f : Change P Q) :
    Solution G A hd hc hG Q (transport G f g) (δ.transport f) where
  bulk := FiniteCoupling.bulkEta_transport hG hc S.bulk f
  defect := Subtype.ext ((FiniteCoupling.eta_natural hA hd hc f g δ).symm.trans (by
    rw [show FiniteCoupling.eta hd hc g δ = 0 from S.defect]
    exact map_zero (f.alg.toLinearMap.lTensor _)))

/-- **The perturbed couplings are a solution if and only if the vector field vanishes** at the
perturbation of the coupling on the defect. -/
theorem perturb_iff (f : Change P Q) (n : (defectTheory G A).SpaceAt Q (h+t)) :
    Solution G A hd hc hG Q (transport G f g) ((δ.transport f).add (.ofSmall n)) ↔
      (S.operations hA).value f n = 0 :=
  ⟨fun S' => S'.defect, fun h0 => ⟨FiniteCoupling.bulkEta_transport hG hc S.bulk f, h0⟩⟩

/-- **Two infinitesimal perturbations of a defect.** The couplings `g` and `δ + X ξ + Y ζ` are a
solution for all infinitesimal parameters, over all changes of the parameters, if and only if `X`
and `Y` are closed and their bracket is zero. -/
theorem pair_iff {X Y : In (defectTheory G A).odd h ⊗[ℂ] R}
    (hX : (defectTheory G A).HasDegree P m X) (hY : (defectTheory G A).HasDegree P n Y) :
    (∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q) {ξ ζ : V}
      (hξ : Q.IsInfinitesimal (m+1) ξ) (hζ : Q.IsInfinitesimal (n+1) ζ),
      Solution G A hd hc hG Q (transport G f g) ((δ.transport f).add (.ofSmall
        ((defectTheory G A).multiple hξ (f.alg.toLinearMap.lTensor _ X) +
          (defectTheory G A).multiple hζ (f.alg.toLinearMap.lTensor _ Y))))) ↔
      (S.operations hA).differential X = 0 ∧ (S.operations hA).differential Y = 0 ∧
        (S.operations hA).bracket X Y = 0 := by
  refine Iff.trans ?_ ((S.operations hA).pair_iff hX hY)
  exact forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Q => forall_congr' fun f => forall_congr' fun ξ => forall_congr' fun ζ =>
      forall_congr' fun hξ => forall_congr' fun hζ => S.perturb_iff hA f _

include S hA in
/-- **The image of a solution under a map of the fields** which preserves the pairings. -/
theorem map {ι' κ' : Type} {G' : PairingData ι' (h+r) (t+s)} {A' : PairingData κ' h t}
    {L : FieldMap G A G' A'} (hL : L.Preserves) (hG' : G'.fields.Compatible)
    (hA' : A'.fields.Compatible) :
    Solution G' A' hd hc hG' P (L.bulk.space g) (L.coupling δ) :=
  ⟨FieldMap.bulkEta_zero hL hG hG' hc S.bulk, FieldMap.eta_zero hL hA hA' hd hc S.defect⟩

end Solution

namespace Interface.Solution

variable {h t : ℕ} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t} {hd : 0 < h+t}
  {hG : G.fields.Compatible} {g₀ g₁ : G.SpaceAt P (h+0+(t+1))} {δ : FiniteCoupling G A P}
  (S : Interface.Solution G A hd hG P g₀ g₁ δ) (hA : A.fields.Compatible)

/-- **The vector field on the interactions of the interface at a solution.** The value at a small
coupling `n` is `η_Y(g₀, g₁, δ + n)`. -/
def operations : HomologicalField (defectTheory G A) P :=
  Wall.homologicalField hG hA hd S.below S.above S.interface

/-- The value is the vector field of `Defect/Interface.lean` at the perturbed coupling. -/
theorem operations_value (f : Change P Q) (n : (defectTheory G A).SpaceAt Q (h+t)) :
    (S.operations hA).value f n = interfaceEta G A hd Q (transport G f g₀) (transport G f g₁)
      ((δ.transport f).add (.ofSmall n)) := rfl

include S hA in
/-- **The image of a solution under a change of the parameters is a solution.** -/
theorem change (f : Change P Q) : Interface.Solution G A hd hG Q (transport G f g₀)
    (transport G f g₁) (δ.transport f) where
  below := FiniteCoupling.bulkEta_transport hG one_pos S.below f
  above := FiniteCoupling.bulkEta_transport hG one_pos S.above f
  interface := Wall.eta_transport hG hA hd S.interface f

/-- **The perturbed couplings are a solution if and only if the vector field vanishes** at the
perturbation of the coupling on the interface. -/
theorem perturb_iff (f : Change P Q) (n : (defectTheory G A).SpaceAt Q (h+t)) :
    Interface.Solution G A hd hG Q (transport G f g₀) (transport G f g₁)
      ((δ.transport f).add (.ofSmall n)) ↔ (S.operations hA).value f n = 0 :=
  ⟨fun S' => S'.interface, fun h0 => ⟨FiniteCoupling.bulkEta_transport hG one_pos S.below f,
    FiniteCoupling.bulkEta_transport hG one_pos S.above f, h0⟩⟩

/-- **Two infinitesimal perturbations of an interface**: they give a solution for all parameters if
and only if both are closed and their bracket is zero. -/
theorem pair_iff {X Y : In (defectTheory G A).odd h ⊗[ℂ] R}
    (hX : (defectTheory G A).HasDegree P m X) (hY : (defectTheory G A).HasDegree P n Y) :
    (∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q) {ξ ζ : V}
      (hξ : Q.IsInfinitesimal (m+1) ξ) (hζ : Q.IsInfinitesimal (n+1) ζ),
      Interface.Solution G A hd hG Q (transport G f g₀) (transport G f g₁) ((δ.transport f).add
        (.ofSmall ((defectTheory G A).multiple hξ (f.alg.toLinearMap.lTensor _ X) +
          (defectTheory G A).multiple hζ (f.alg.toLinearMap.lTensor _ Y))))) ↔
      (S.operations hA).differential X = 0 ∧ (S.operations hA).differential Y = 0 ∧
        (S.operations hA).bracket X Y = 0 := by
  refine Iff.trans ?_ ((S.operations hA).pair_iff hX hY)
  exact forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Q => forall_congr' fun f => forall_congr' fun ξ => forall_congr' fun ζ =>
      forall_congr' fun hξ => forall_congr' fun hζ => S.perturb_iff hA f _

end Interface.Solution

end HTProof.Defect
end
