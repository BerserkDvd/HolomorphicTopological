module

public import HTProof.Fields.Solutions.HomologicalIdentities

/-!
# The vector field of a bulk theory at a solution

Layer D, for statement D5 of `SPEC.md`, section 5. For a zero `g` of eta the vector field
`n ↦ η(g + n)` is a homological vector field (`PairingData.homologicalField`). So it has the
operations on interactions of `HomologicalField`: the differential, the bracket and the triple
operation. Its differential is the linear part `PairingData.differential` of eta at `g`, on
interactions of both parities with any coefficients (`PairingData.homologicalField_differential`).

For the sums over graphs with the signs of Wick's theorem the parameters are
`P.withLoop (loopSign (H+T))`, also in the equation for `g`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Koszul TensorProduct OddExtension
open Quantum (Change transport)
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

variable {ι : Type} {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H+T) (hG : G.fields.Compatible)

/-- **The vector field of a theory at a solution** `g`: its value at a small coupling `n` is
`η(g + n)`. -/
def Operator.PairingData.homologicalField {g : G.SpaceAt P (H+T)} (hg : G.eta hd hG P g = 0) :
    HomologicalField G P where
  value {_} _ _ {Q} f n := G.eta hd hG Q (transport G f g + n)
  natural {_ _} _ _ _ _ {Q S} f k n := by
    refine (congrArg Subtype.val (G.eta_natural hd hG Q S k.alg k.ideal k.graded k.hbar _)).trans ?_
    refine congrArg (fun x => (G.eta hd hG S x).val) (Subtype.ext ?_)
    exact (map_add _ _ _).trans (congrArg (· + _) (f.compose_tensor k g.val).symm)
  zero := by
    have h1 : transport G (Deformation.identity P) g + 0 = g :=
      Subtype.ext ((add_zero _).trans (LinearMap.lTensor_id_apply _ _ g.val))
    rw [h1, hg]
  square {_} _ _ {Q} f n := by
    refine Eq.trans ?_ (G.eta_square hd hG Q (transport G f g + n))
    refine congrArg (fun x => (coeff Q.parity).lTensor _ (G.eta hd hG Q.extend x).val)
      (Subtype.ext ?_)
    refine Eq.trans ?_ (congrArg (· + _) (map_add _ _ _).symm)
    exact (congrArg (· + _) (f.compose_tensor (Quantum.inclusion Q) g.val)).trans
      (add_assoc _ _ _).symm

namespace Operator.PairingData

open Infinitesimals

variable {g : G.SpaceAt P (H+T)} (hg : G.eta hd hG P g = 0)

/-- On the interactions of the total parity `H+T+1` the differential of the vector field
`homologicalField` is the one of statement D5. For the proof these interactions are multiplied by
one odd parameter. -/
private theorem compare_odd (X : In G.odd H ⊗[ℂ] R) (hX : G.homogeneous P (H+T+1) X) :
    (G.homologicalField hd hG hg).differential X = G.differential hd hG g X := by
  let x := G.markedClass P X (flip_prev _) hX
  let c : G.SpaceAt P.extend (H+T) :=
    ⟨x.val, couplings_mono _ _ _ _ (fresh P).le x.prop⟩
  have h := (G.homologicalField hd hG hg).value_direction (m := 0) hX (Quantum.inclusion P)
    (P.theta_infinitesimal odd_one) (c := c) (mark_eq_rightMul X)
  rw [← mark_eq_rightMul] at h
  have e := G.differential_odd hd hG P X g hX
  rw [linearPart_at_zero _ _ _ _ _ (by rw [eta_over, hg, over_zero])] at e
  have he := congrArg ((coeff P.parity).lTensor _) (h.symm.trans e.symm)
  rwa [coeff_mark_tensor, coeff_mark_tensor] at he

/-- The multiplication by `P.dual`, the product of the two new odd parameters, from the right is the
multiplication by the first parameter followed by the multiplication by the second one. -/
private theorem dual_mark (X : In G.odd H ⊗[ℂ] R) :
    rightMul _ P.dual (P.dualInclusion.alg.toLinearMap.lTensor _ X) =
      (mark P.extend.parity).lTensor _ ((mark P.parity).lTensor _ X) := by
  rw [rightMul_even P.dual_even, ← P.dual_tensor X]
  exact congrArg (coeffMul _ P.dual)
    ((Quantum.inclusion P).compose_tensor (Quantum.inclusion P.extend) X)

/-- On the interactions of the total parity `H+T` the differential of the vector field
`homologicalField` is the one of statement D5. For the proof these interactions are multiplied by
the product of two odd parameters. -/
private theorem compare_even (X : In G.odd H ⊗[ℂ] R) (hX : G.homogeneous P (H+T) X) :
    (G.homologicalField hd hG hg).differential X = G.differential hd hG g X := by
  let x := G.markDir (fresh P) _ _ (flip_prev _) (G.markedClass P X (flip_next _) hX)
  let c : G.SpaceAt P.extend.extend (H+T) :=
    ⟨x.val, couplings_mono _ _ _ _ (fresh P).lift.le x.prop⟩
  have hx : G.HasDegree P 1 X :=
    hX.congr (by rw [pow_add _ (H+T)]; norm_num)
  have h := (G.homologicalField hd hG hg).value_direction hx P.dualInclusion
    (P.dual_infinitesimal even_two) (c := c) (dual_mark G X).symm
  rw [dual_mark] at h
  have e := congrArg ((mark P.extend.parity).lTensor _) (G.differential_even hd hG P X g hX)
  rw [← G.markDir_val (fresh P) (flip_next _), mark_oppositePart,
    linearPart_at_zero _ _ _ _ _ (by rw [eta_over, eta_over, hg, over_zero, over_zero])] at e
  have ht : transport G P.dualInclusion g = G.over (G.over g) :=
    Subtype.ext ((Quantum.inclusion P).compose_tensor (Quantum.inclusion P.extend) g.val)
  change (G.eta hd hG _ (transport G P.dualInclusion g + c)).val = _ at h
  rw [ht] at h
  have he := congrArg (fun z => (coeff P.parity).lTensor _
    ((coeff P.extend.parity).lTensor _ z)) (h.symm.trans e.symm)
  simpa only [coeff_mark_tensor] using he

/-- **The first Taylor coefficient of the vector field at a solution is the differential of
statement D5**, for interactions of both parities and with any coefficients. -/
theorem homologicalField_differential :
    (G.homologicalField hd hG hg).differential = G.differential hd hG g := by
  apply LinearMap.ext
  intro X
  rw [← parityPart_add (F := G) (P := P) (d := H+T) X, map_add, map_add]
  exact congrArg₂ (· + ·) (G.compare_even hd hG hg _ (parityPart_homogeneous _))
    (G.compare_odd hd hG hg _ (parityPart_homogeneous _))

end Operator.PairingData

end HTProof.Pairing
end
