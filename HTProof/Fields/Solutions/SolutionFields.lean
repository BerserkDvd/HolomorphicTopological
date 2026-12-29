module

public import HTProof.Fields.Solutions.BulkSolution
public import HTProof.Fields.Wall.LinearPart
public import HTProof.Fields.Wall.Natural
public import HTProof.Fields.Wall.PerturbedCoupling

/-!
# The vector field at a solution

Layer D, for statement D5 of `SPEC.md` with a defect (section 7). At a zero of the vector field `η`,
that is, at a theory, the values of `η` for the sum of the solution and a small coupling `n` are a
homological vector field in `n` (`HomologicalField`). So the interactions have the differential, the
bracket and the triple operation of `HomologicalBrackets.lean`, with the identities of
`HomologicalIdentities.lean`. There are three cases.

* `Operator.PairingData.homologicalField`: in `BulkSolution.lean`, a theory without a defect,
  with `η(g) = 0`. For `g = 0` it is the free theory. Here `η` is
  `PairingData.eta`, which does not contain the sign `χ` of `SPEC.md`. For even `H+T` it is the `η`
  of `SPEC.md` for the loop parameter `(-1)^((H+T)/2) ħ` in the place of `ħ`, and a zero is a theory
  for this loop parameter. This matters only for `T = 0` and `H ≡ 2` modulo 4.
* `Defect.Intrinsic.FiniteCoupling.homologicalField`: a defect of dimension `h+t ≥ 1` and of any
  codimension in a theory with the coupling `g`, with a coupling `δ` on the defect, for `η(g) = 0`
  and `η_Y(g, δ) = 0`. The interactions are the ones on the defect.
* `Defect.Intrinsic.Wall.homologicalField`: a wall between the couplings `g₀` and `g₁` with a
  coupling `δ` on the wall, for `η(g₀) = η(g₁) = 0` and `η_Y(g₀, g₁, δ) = 0`. The interactions are
  the ones on the wall.

The coupling `δ` need not be small, as in statement D12 of `SPEC.md`. For a wall the differential is
the linear part of the vector field, up to the sign `(-1)^(h+t+1)`
(`Wall.differential_eq_linearPart`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Koszul TensorProduct OddExtension
open Quantum (Change transport)
open scoped Classical

variable {R V W : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] [Ring W] [Algebra ℂ W]
  {P : Parameters R} {Q : Parameters V} {S : Parameters W}

/-! ### Defects -/

namespace Defect.Intrinsic

variable {ι κ : Type} {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

namespace FiniteCoupling

/-- The sum of the image of a coupling on the defect and a small coupling after a change of the
parameters. -/
theorem transport_add_small (δ : FiniteCoupling G A P) (f : Change P Q)
    (n : (theory G.odd A r).SpaceAt Q (h+t)) (k : Change Q S) :
    ((δ.transport f).add (.ofSmall n)).transport k =
      (δ.transport (Deformation.compose f k)).add
        (.ofSmall (Quantum.transport (theory G.odd A r) k n)) :=
  Subtype.ext ((map_add _ _ _).trans (congrArg (· + _) (f.compose_tensor k δ.val).symm))

/-- The sum of the image of a coupling on the defect and a small coupling after a shift by a new odd
parameter. -/
theorem shift_add_small (δ : FiniteCoupling G A P) (f : Change P Q)
    (n : (theory G.odd A r).SpaceAt Q (h+t)) (u : (theory G.odd A r).SpaceAt Q (h+t+1)) :
    ((δ.transport f).add (.ofSmall n)).shift u =
      (δ.transport (Deformation.compose f (Quantum.inclusion Q))).add
        (.ofSmall ((theory G.odd A r).shiftCoupling Q n u)) := by
  refine Subtype.ext ((congrArg (· + _) (map_add _ _ _)).trans ((_root_.add_assoc _ _ _).trans ?_))
  exact congrArg (· + _) (f.compose_tensor (Quantum.inclusion Q) δ.val).symm

/-- The sum with the small coupling zero. -/
theorem transport_identity_add_zero (δ : FiniteCoupling G A P) :
    (δ.transport (Deformation.identity P)).add (.ofSmall 0) = δ :=
  Subtype.ext ((add_zero _).trans (LinearMap.lTensor_id_apply _ _ δ.val))

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  {g : G.SpaceAt P (h+r+(t+s))} {δ : FiniteCoupling G A P}

/-- The images of a zero of the vector field of the bulk are zeros. -/
theorem bulkEta_transport (hg : bulkEta hG (dim_pos hc) g = 0) (f : Change P Q) :
    bulkEta hG (dim_pos hc) (Quantum.transport G f g) = 0 :=
  Subtype.ext ((bulkEta_natural hG hc f g).symm.trans (by
    rw [hg]; exact map_zero (f.alg.toLinearMap.lTensor _)))

/-- **The vector field on the interactions of a defect at a solution**, for a defect of any
codimension: the coupling `g` of the bulk and the coupling `δ` on the defect are a zero of the
vector field. The value at a small coupling `n` on the defect is `η_Y(g, δ + n)`. -/
def homologicalField (hg : bulkEta hG (dim_pos hc) g = 0) (hδ : eta hd hc g δ = 0) :
    HomologicalField (theory G.odd A r) P where
  value f n := eta hd hc (Quantum.transport G f g) ((δ.transport f).add (.ofSmall n))
  natural f k n := by
    refine (eta_natural hA hd hc k _ _).trans ?_
    rw [transport_add_small]
    refine congrArg (fun x => (eta hd hc x _).val) (Subtype.ext ?_)
    exact (f.compose_tensor k g.val).symm
  zero := by
    rw [transport_identity_add_zero]
    refine (congrArg (fun x => eta hd hc x δ) (Subtype.ext ?_)).trans hδ
    exact LinearMap.lTensor_id_apply _ _ g.val
  square {_} _ _ {Q} f n := by
    have h1 := square_zero hG hA hd hc (Quantum.transport G f g) ((δ.transport f).add (.ofSmall n))
    rw [bulkEta_transport hG hc hg f, WaveSum.shiftCoupling_zero, shift_add_small] at h1
    refine Eq.trans (congrArg (fun x => (coeff Q.parity).lTensor _ (eta hd hc x _).val) ?_) h1
    exact Subtype.ext (f.compose_tensor (Quantum.inclusion Q) g.val)

end FiniteCoupling

/-! ### Walls -/

namespace Wall

variable {G : PairingData ι (h+0) (t+1)} (hG : G.fields.Compatible) (hA : A.fields.Compatible)
  (hd : 0 < h+t) {g₀ g₁ : G.SpaceAt P (h+0+(t+1))} {δ : FiniteCoupling G A P}

/-- **The vector field on the interactions of a wall at a solution**: the couplings `g₀` below the
wall and `g₁` above it and the coupling `δ` of the wall are a zero of the vector field. The value at
a small coupling `n` on the wall is `η_Y(g₀, g₁, δ + n)`. -/
def homologicalField (h₀ : bulkEta hG (dim_pos one_pos) g₀ = 0)
    (h₁ : bulkEta hG (dim_pos one_pos) g₁ = 0) (hδ : eta hd g₀ g₁ δ = 0) :
    HomologicalField (theory G.odd A 0) P where
  value f n := eta hd (transport G f g₀) (transport G f g₁) (perturbed (δ.transport f) n)
  natural f k n := by
    refine (eta_natural hG hA hd k _ _ _).trans ?_
    rw [perturbed, FiniteCoupling.transport_add_small]
    have h2 (g : G.SpaceAt P (h+0+(t+1))) : transport G k (transport G f g) =
        transport G (Deformation.compose f k) g := Subtype.ext (f.compose_tensor k g.val).symm
    rw [h2, h2]
    rfl
  zero := by
    have h2 (g : G.SpaceAt P (h+0+(t+1))) : transport G (Deformation.identity P) g = g :=
      Subtype.ext (LinearMap.lTensor_id_apply _ _ g.val)
    rw [perturbed, FiniteCoupling.transport_identity_add_zero, h2, h2, hδ]
  square {_} _ _ {Q} f n := by
    have h1 := square_zero hG hA hd (transport G f g₀) (transport G f g₁)
      (perturbed (δ.transport f) n)
    have h2 (g : G.SpaceAt P (h+0+(t+1))) : transport G (Quantum.inclusion Q) (transport G f g) =
        transport G (Deformation.compose f (Quantum.inclusion Q)) g :=
      Subtype.ext (f.compose_tensor (Quantum.inclusion Q) g.val).symm
    rw [FiniteCoupling.bulkEta_transport hG one_pos h₀ f,
      FiniteCoupling.bulkEta_transport hG one_pos h₁ f, WaveSum.shiftCoupling_zero,
      WaveSum.shiftCoupling_zero, h2, h2, perturbed, FiniteCoupling.shift_add_small] at h1
    exact h1

include hG hA in
/-- The image of a solution under a change of the parameters is a solution. -/
theorem eta_transport (hδ : eta hd g₀ g₁ δ = 0) (f : Change P Q) :
    eta hd (transport G f g₀) (transport G f g₁) (δ.transport f) = 0 :=
  Subtype.ext ((eta_natural hG hA hd f g₀ g₁ δ).symm.trans (by
    rw [hδ]; exact map_zero (f.alg.toLinearMap.lTensor _)))

variable (h₀ : bulkEta hG (dim_pos one_pos) g₀ = 0) (h₁ : bulkEta hG (dim_pos one_pos) g₁ = 0)
  (hδ : eta hd g₀ g₁ δ = 0)

/-- **The vector field at a solution with more parameters** is the vector field at the image of the
solution. -/
theorem homologicalField_over (f : Change P Q) : (homologicalField hG hA hd h₀ h₁ hδ).over f =
    homologicalField hG hA hd (FiniteCoupling.bulkEta_transport hG one_pos h₀ f)
      (FiniteCoupling.bulkEta_transport hG one_pos h₁ f) (eta_transport hG hA hd hδ f) := by
  refine HomologicalField.ext fun {W} _ _ {S} g n => ?_
  have h2 (g₀ : G.SpaceAt P (h+0+(t+1))) : transport G (Deformation.compose f g) g₀ =
      transport G g (transport G f g₀) := Subtype.ext (f.compose_tensor g g₀.val)
  have h3 : δ.transport (Deformation.compose f g) = (δ.transport f).transport g :=
    Subtype.ext (f.compose_tensor g δ.val)
  let k := Deformation.compose f g
  change eta hd (transport G k g₀) (transport G k g₁) (perturbed (δ.transport k) n) =
    eta hd (transport G g (transport G f g₀)) (transport G g (transport G f g₁))
      (perturbed ((δ.transport f).transport g) n)
  rw [h2, h2, h3]

/-- **The differential of a wall is the linear part of the vector field**, up to the sign which
comes from the position of the new odd parameter. -/
theorem differential_eq_linearPart (u : (theory G.odd A 0).SpaceAt P (h+t+1)) :
    linearPart hd g₀ g₁ δ u =
      (-1 : ℂ) ^ (h+t+1) • (homologicalField hG hA hd h₀ h₁ hδ).differential u.val := by
  let F := theory G.odd A 0
  let D := homologicalField hG hA hd h₀ h₁ hδ
  let c : F.SpaceAt P.extend (h+t) := F.shiftCoupling P 0 u
  have hu : F.HasDegree P 0 ((-1 : ℂ) ^ (h+t+1) • u.val) :=
    (PairingData.homogeneous_of_mem u.prop).smul _
  have h1 := D.value_direction hu (Quantum.inclusion P) (P.theta_infinitesimal odd_one) (c := c) (by
    change (base P.parity).toLinearMap.lTensor _ (0 : F.SpaceAt P (h+t)).val +
      F.moveTheta P u.val = _
    rw [F.moveTheta_val, ← mark_eq_rightMul, map_smul]
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _))
  rw [← mark_eq_rightMul] at h1
  have h2 := congrArg ((coeff P.parity).lTensor _) h1
  rw [coeff_mark_tensor, map_smul] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun x => (coeff P.parity).lTensor _ (eta hd _ _ x).val) (Subtype.ext ?_)
  exact congrArg (_ + ·) ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm

end Wall

end Defect.Intrinsic

end HTProof.Pairing
end
