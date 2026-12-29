module

public import HTProof.Fields.DefectNatural
public import HTProof.Fields.OrientedWickExistence
public import HTProof.Fields.DefectSquareCoefficient
public import HTProof.Fields.ParameterScale

/-!
# The vector field squares to zero for a defect without fields of its own

Layer D, for statement D8 of `SPEC.md`, section 7, in particular for D1. A bulk theory has a linear
defect without fields of its own, which can be a point. The vector field on the pairs `(g, δ)` of a
bulk coupling and a coupling on the defect is `(bulkEta, defectEta)`, with the signs of Wick's
theorem as in `OrientedWickTheory.lean`. Let `(g', δ')` be the pair shifted by an odd parameter `θ`
times the value of the vector field at `(g, δ)`. This file proves that the coefficient of `θ` in
`defectEta g' δ'` is zero (`square_zero`). No equation on the couplings is assumed. The first
component `bulkEta` is eta of the bulk theory with the loop parameter `±ħ`, and for eta the
statement is `eta_square`.

For the sums with other signs, called the auxiliary sums in `OrientedWickTheory.lean`, the statement
is `defect_square`. There the couplings are shifted along `(eta, (-1)^(r+s) defectMC)`. The proof
applies it to a rescaled theory. Let `κ` be `pairingFactor` and `v` be `lineFactor`, for `c = i`.
For the theory with the pairing multiplied by `κ` and the couplings `(g, v δ)`, the direction of the
shift is

  `(κ bulkEta g, κ v defectEta g δ)`

by `bulkEta_scaled` and `defectMC_scaled`. So the shifted couplings are `(g', v δ')` with `κ θ` in
place of `θ` (`shift_bulk`, `shift_line`).

The substitution of `κ θ` for `θ` is a morphism of parameter algebras (`Deformation.scale`). It
multiplies the coefficient of `θ` by `κ` (`coeff_scale_tensor`), and `defectMC` commutes with it
(`defectMC_natural`). By `defectMC_scaled` the value of `defectMC` at `(g', v δ')` is
`(-1)^(r+s) κ v defectEta g' δ'`. So `defect_square` says that `(-1)^(r+s) κ^2 v` times the
coefficient of `θ` in `defectEta g' δ'` is zero, and this factor is not zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Oriented

open Operator TensorProduct Koszul OddExtension
open Intrinsic (bulkEta)
open Complex (I)
open Deformation (scale scale_shift)
open Quantum (Change transport)
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ} {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)}

/-- The substitution of `a θ` for `θ` multiplies the coefficient of `θ` by `a`. -/
theorem coeff_scale_tensor {M : Type} [AddCommGroup M] [Module ℂ M] (a : ℂ)
    (x : M ⊗[ℂ] Ext P.parity) :
    (coeff P.parity).lTensor M ((scale P a).alg.toLinearMap.lTensor M x) =
      a • (coeff P.parity).lTensor M x := by
  induction x using TensorProduct.inductionOn with
  | tmul m y => exact (congrArg (m ⊗ₜ[ℂ] ·) (coeff_pair _ _ _)).trans (tmul_smul a m _)
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]

section Rescaled

variable (hG : G.fields.Compatible) (hc : 0 < r+s) {c : ℂ} (h2 : c = I ∨ c = -I)
  (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd P h t r)

include hG h2 in
/-- Let `c` be `i` or `-i`, let `κ` be `pairingFactor`, and let `v` be `lineFactor`. The value of
the auxiliary vector field `defectMC` of the rescaled theory at `g` and `v δ` is `(-1)^(r+s) κ v`
times `defectEta g δ`. -/
theorem defectMC_scaled :
    (defectMC (G := G.scale (pairingFactor h t r s c)) P g (lineFactor h t r s c • δ) hc).val =
      ((-1) ^ (r+s) * (pairingFactor h t r s c * lineFactor h t r s c)) •
        (defectEta hc g δ).val := by
  obtain ⟨B⟩ := presentation_exists G P _ g
  obtain ⟨Y⟩ := presentation_exists (labels G.odd h t r) P _ δ
  rw [defectEta_eq B Y hG hc]
  exact (defectMC_eq (G := G.scale (pairingFactor h t r s c)) (presentBulk B _)
    (presentLine Y _ (lineFactor h t r s c)) (G.scale_compatible _ hG) hc).trans
    (eta_scaled B Y hc h2)

include h2 in
/-- Let `c` be `i` or `-i`, and let `κ` be `pairingFactor`. The bulk coupling shifted along eta of
the rescaled theory is the coupling shifted along `bulkEta`, with `κ θ` in place of `θ`. -/
theorem shift_bulk : (G.scale (pairingFactor h t r s c)).shiftCoupling P g
      ((G.scale (pairingFactor h t r s c)).eta (dim_pos hc) (G.scale_compatible _ hG) P g) =
    transport G (scale P (pairingFactor h t r s c))
      (G.shiftCoupling P g (bulkEta hG (dim_pos hc) g)) := by
  rw [scale_shift]
  exact congrArg (G.shiftCoupling P g) (Subtype.ext (bulkEta_scaled hG h2 (dim_pos hc)))

include hG h2 in
/-- Let `c` be `i` or `-i`, and let `κ` be `pairingFactor`. The coupling on the defect, multiplied
by `lineFactor` and shifted along `defectDirection` of the rescaled theory, is the coupling shifted
along `defectEta` and multiplied by `lineFactor`, with `κ θ` in place of `θ`. -/
theorem shift_line : (labels G.odd h t r).shiftCoupling P (lineFactor h t r s c • δ)
      (defectDirection (G := G.scale (pairingFactor h t r s c)) P g
        (lineFactor h t r s c • δ) hc) =
    transport (labels G.odd h t r) (scale P (pairingFactor h t r s c))
      (lineFactor h t r s c • (labels G.odd h t r).shiftCoupling P δ (defectEta hc g δ)) := by
  rw [← shiftCoupling_smul, scale_shift]
  refine congrArg _ (Subtype.ext ?_)
  change (-1 : ℂ) ^ (r+s) • (defectMC (G := G.scale (pairingFactor h t r s c)) P g
    (lineFactor h t r s c • δ) hc).val = pairingFactor h t r s c • lineFactor h t r s c •
      (defectEta hc g δ).val
  rw [defectMC_scaled hG hc h2, smul_smul, smul_smul]
  refine congrArg (· • _) ?_
  linear_combination (pairingFactor h t r s c * lineFactor h t r s c) * negOne_sq (r+s)

end Rescaled

variable {S : Type} [Ring S] [Algebra ℂ S] {Q : Parameters S}

/-- The vector field on the coupling of a defect without fields of its own commutes with morphisms
of parameter algebras. -/
theorem defectEta_natural (hG : G.fields.Compatible) (hc : 0 < r+s) (f : Change P Q)
    (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd P h t r) :
    f.alg.toLinearMap.lTensor _ (defectEta hc g δ).val =
      (defectEta hc (transport G f g) (transport (labels G.odd h t r) f δ)).val := by
  let κ := pairingFactor h t r s I
  let v := lineFactor h t r s I
  have h1 := congrArg Subtype.val (defectMC_natural (G := G.scale κ) f.alg f.ideal f.graded
    (G.scale_compatible κ hG) hc f.hbar g (v • δ))
  have h2 : (labels G.odd h t r).mapCoupling P Q f.alg f.ideal f.graded (v • δ) =
      v • transport (labels G.odd h t r) f δ := Subtype.ext (map_smul _ v δ.val)
  have h3 : f.alg.toLinearMap.lTensor _ (defectMC (G := G.scale κ) P g (v • δ) hc).val =
      (defectMC (G := G.scale κ) Q (transport G f g)
        (v • transport (labels G.odd h t r) f δ) hc).val :=
    h1.trans (congrArg (fun x => (defectMC (G := G.scale κ) Q (transport G f g) x hc).val) h2)
  rw [defectMC_scaled hG hc (.inl rfl), defectMC_scaled hG hc (.inl rfl), map_smul] at h3
  exact smul_right_injective _ (mul_ne_zero (sign_ne_zero _) (factor_ne_zero Complex.I_ne_zero)) h3

/-- **D1 for a bulk theory with a linear defect without fields of its own**, which can be a point.
The `θ`-coefficient of the vector field on the coupling of the defect, at the two couplings shifted
by `θ` times the vector field, is zero. -/
theorem square_zero (hG : G.fields.Compatible) (hc : 0 < r+s) (g : G.SpaceAt P (h+r+(t+s)))
    (δ : Coupling G.odd P h t r) : (coeff P.parity).lTensor _
      (defectEta (P := P.extend) hc
        (G.shiftCoupling P g (Intrinsic.bulkEta hG (dim_pos hc) g))
        ((labels G.odd h t r).shiftCoupling P δ (defectEta hc g δ))).val = 0 := by
  let κ := pairingFactor h t r s I
  let v := lineFactor h t r s I
  let F := G.scale κ
  let f := scale P κ
  let g' := G.shiftCoupling P g (bulkEta hG (dim_pos hc) g)
  let δ' := (labels G.odd h t r).shiftCoupling P δ (defectEta hc g δ)
  have hF : F.fields.Compatible := G.scale_compatible κ hG
  have h1 : (coeff P.parity).lTensor _ (defectMC (G := F) P.extend (transport G f g')
      (transport (labels G.odd h t r) f (v • δ')) hc).val = 0 := by
    have h3 := defect_square (G := F) hF hc (dim_pos hc) P g (v • δ)
    rw [shift_bulk hG hc (.inl rfl)] at h3
    rw [← shift_line hG hc (.inl rfl)]
    exact h3
  have h2 : (defectMC (G := F) P.extend (transport G f g')
      (transport (labels G.odd h t r) f (v • δ')) hc).val =
        f.alg.toLinearMap.lTensor _ (defectMC (G := F) P.extend g' (v • δ') hc).val :=
    (congrArg Subtype.val
      (defectMC_natural (G := F) f.alg f.ideal f.graded hF hc f.hbar g' (v • δ'))).symm
  rw [h2, coeff_scale_tensor, defectMC_scaled hG hc (.inl rfl), map_smul, smul_smul] at h1
  exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero
    (Intrinsic.defectFactor_ne_zero _ _ Complex.I_ne_zero)
    (mul_ne_zero (sign_ne_zero _) (factor_ne_zero Complex.I_ne_zero)))

end HTProof.Pairing.Defect.Oriented
end
