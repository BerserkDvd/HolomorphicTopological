module

public import HTProof.Fields.TangentSquare

/-!
# Lifting a solution across a square-zero ideal

D1 and D5. Suppose the vector field at a chosen coupling takes values in
a stable square-zero ideal J. Changing the lift by x in J changes the
residual by exactly the linear part applied to x, and leaves both linear
maps unchanged. The odd shift makes the residual closed. Its class modulo
boundaries vanishes exactly when a correction in J solves the equation.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul OddExtension

variable {ι R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {H T : ℕ}
  (G : PairingData ι H T) (hd : 0 < H + T) (hG : G.fields.Compatible)
  (g : G.SpaceAt P (H + T)) (J : Infinitesimals P)

theorem perturb_add (x y : G.Direction J (H + T)) :
    G.perturb g J (x + y) = G.perturb (G.perturb g J x) J y := by
  apply Subtype.ext
  exact (add_assoc g.val x.val y.val).symm

/-- The linear part on J depends only on the coupling modulo J. -/
theorem linearPart_perturb (x : G.Direction J (H + T)) :
    G.linearPart hd hG (G.perturb g J x) J = G.linearPart hd hG g J := by
  apply LinearMap.ext
  intro y
  have h := congrArg Subtype.val (map_add (G.linearPart hd hG g J) x y)
  rw [Submodule.coe_add, linearPart_val, perturb_add, linearPart_val] at h
  apply Subtype.ext
  rw [linearPart_val]
  rw [← sub_eq_iff_eq_add'] at h
  rw [← h]
  abel

theorem oppositePart_perturb (x : G.Direction J (H + T)) :
    G.oppositePart hd hG (G.perturb g J x) J = G.oppositePart hd hG g J := by
  rw [oppositePart, over_perturb, linearPart_perturb]
  rfl

variable (e : G.Direction J (H + T + 1))

/-- The exact change of residual when the lift changes. -/
theorem eta_perturb_of_residual (he : (G.eta hd hG P g).val = e.val)
    (x : G.Direction J (H + T)) :
    (G.eta hd hG P (G.perturb g J x)).val =
      (e + G.linearPart hd hG g J x).val := by
  rw [Submodule.coe_add, linearPart_val, he, add_sub_cancel]

/-- The Bianchi identity for a residual in J, before a lift has been found. -/
theorem residual_closed (he : (G.eta hd hG P g).val = e.val) :
    G.oppositePart hd hG g J e = 0 := by
  let s := (-1 : ℂ) ^ (H + T + 1)
  have hs : s ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have shift : G.perturb (G.over g) J.lift (s • G.markDir J _ _ (flip_prev _) e) =
      G.shiftCoupling P g (G.eta hd hG P g) := by
    apply Subtype.ext
    change (G.over g).val + s • (G.markDir J _ _ (flip_prev _) e).val =
      (G.over g).val + G.moveTheta P (G.eta hd hG P g).val
    rw [moveTheta_val, he, markDir_val]
  have h : G.linearPart hd hG (G.over g) J.lift
      (s • G.markDir J _ _ (flip_prev _) e) = 0 := by
    apply Subtype.ext
    rw [linearPart_val, shift, eta_shift, eta_over, sub_self, Submodule.coe_zero]
  rw [map_smul, ← mark_oppositePart] at h
  apply G.markDir_injective J (flip_next _)
  rw [map_zero]
  exact (smul_eq_zero.mp h).resolve_left hs

theorem residual_opposite_linear (he : (G.eta hd hG P g).val = e.val)
    (x : G.Direction J (H + T)) :
    G.oppositePart hd hG g J (G.linearPart hd hG g J x) = 0 := by
  have h := G.residual_closed hd hG _ J _ (G.eta_perturb_of_residual hd hG g J e he x)
  rwa [oppositePart_perturb, map_add, G.residual_closed hd hG g J e he, zero_add] at h

/-- The tangent differential on J squares to zero already at a solution modulo J. -/
theorem tangentDifferential_sq_mod (he : (G.eta hd hG P g).val = e.val) :
    (G.tangentDifferential hd hG g J)^2 = 0 := by
  rw [sq]
  apply LinearMap.ext
  rintro ⟨x, y⟩
  refine Prod.ext (G.residual_opposite_linear hd hG g J e he x) ?_
  change G.linearPart hd hG g J (G.oppositePart hd hG g J y) = 0
  have he' : (G.eta hd hG P.extend (G.over g)).val = (G.liftDir J _ e).val := by
    rw [eta_over, over_val, he, liftDir_val]
  apply G.twice_injective J (H + T + 1)
  rw [map_zero, ← twice_linearPart, twice, LinearMap.comp_apply, mark_oppositePart,
    ← mark_oppositePart]
  rw [G.residual_opposite_linear hd hG (G.over g) J.lift _ he', map_zero]

/-- The residual modulo the image of the linearized equation. By
`residual_closed` and `residual_opposite_linear` it represents a cohomology class. -/
def liftObstruction :=
  (LinearMap.range (G.linearPart hd hG g J)).mkQ e

theorem liftObstruction_add (x : G.Direction J (H + T)) :
    G.liftObstruction hd hG g J (e + G.linearPart hd hG g J x) =
      G.liftObstruction hd hG g J e := by
  rw [liftObstruction, liftObstruction, map_add, add_eq_left, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨x, rfl⟩

theorem liftObstruction_eq_zero_iff (he : (G.eta hd hG P g).val = e.val) :
    G.liftObstruction hd hG g J e = 0 ↔
      ∃ x : G.Direction J (H + T), G.eta hd hG P (G.perturb g J x) = 0 := by
  rw [liftObstruction, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨-y, Subtype.ext ?_⟩
    rw [G.eta_perturb_of_residual hd hG g J e he, map_neg (G.linearPart hd hG g J) y, hy, add_neg_cancel]
    rfl
  · rintro ⟨x, hx⟩
    have h : e + G.linearPart hd hG g J x = 0 := by
      apply Subtype.ext
      rw [← G.eta_perturb_of_residual hd hG g J e he, hx]
      rfl
    exact ⟨-x, by rw [map_neg (G.linearPart hd hG g J) x, ← eq_neg_of_add_eq_zero_left h]⟩

/-- Once one correction is known, the others are precisely its translates
by closed directions. -/
theorem corrections_iff {x : G.Direction J (H + T)}
    (hx : G.eta hd hG P (G.perturb g J x) = 0) (y : G.Direction J (H + T)) :
    G.eta hd hG P (G.perturb g J y) = 0 ↔ y - x ∈ LinearMap.ker (G.linearPart hd hG g J) := by
  rw [LinearMap.mem_ker, map_sub (G.linearPart hd hG g J) y x, sub_eq_zero, Subtype.ext_iff, Subtype.ext_iff,
    linearPart_val, linearPart_val, hx, sub_left_inj]

end HTProof.Pairing.Operator.PairingData
end
