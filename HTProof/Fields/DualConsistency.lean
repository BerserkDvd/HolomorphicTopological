module

public import HTProof.Fields.Differential
public import HTProof.Fields.Faithfulness

/-!
# The first-order master equation

Layer D, D5. For coupling-parity directions h use the fresh even
parameter s = θ₁θ₂, and for opposite parity use a single θ on
the right. The first-order identity is exact at any base point.
At a zero it detects the kernel of the differential by D4.
The sums here are without the signs `χ` and `χ'` of `SPEC.md`, section
4.3, and the differential is taken at the loop parameter `ħ`. With the
signs see `Bulk.firstOrder` and `Bulk.bothParities`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator TensorProduct
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

open OddExtension

namespace Operator.PairingData

open JetWord

variable {ι β : Type} {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H+T)
  (hG : G.fields.Compatible)

section SquareZero

variable (g : G.SpaceAt P (H+T)) (J : Infinitesimals P)

/-- At a zero of eta, a perturbation in a square-zero ideal satisfies the master
equation at a prescribed positive scale exactly when its linear part vanishes. -/
theorem linearPart_consistency (hg : G.eta hd hG P g = 0) (x : G.Direction J (H+T))
    (L : ℝ) (hL : 0 < L) :
    G.defectVanishes P (G.perturb g J x) hG hd L ↔ G.linearPart hd hG g J x = 0 := by
  rw [← G.consistency_at P _ hG hd L hL,Subtype.ext_iff,Subtype.ext_iff,
    G.linearPart_at_zero hd hG g J hg]
  rfl

end SquareZero

open Infinitesimals

variable (P : Parameters R) (g : G.SpaceAt P (H+T)) (h : In G.odd H ⊗[ℂ] R)

def oddPerturb (hh : G.homogeneous P (H+T+1) h) : G.SpaceAt P.extend (H+T) :=
  G.perturb (G.over g) (fresh P) (G.markedClass P h (flip_prev _) hh)

theorem oddPerturb_val (hh : G.homogeneous P (H+T+1) h) :
    (G.oddPerturb P g h hh).val = (G.over g).val + (mark P.parity).lTensor _ h := rfl

theorem eta_oddPerturb (hh : G.homogeneous P (H+T+1) h) :
    (G.eta hd hG P.extend (G.oddPerturb P g h hh)).val =
      (G.over (G.eta hd hG P g)).val + (mark P.parity).lTensor _ (G.differential hd hG g h) := by
  rw [G.differential_odd hd hG P h g hh,linearPart_val,eta_over,add_sub_cancel]
  rfl

def dualPerturb (hh : G.homogeneous P (H+T) h) : G.SpaceAt P.extend.extend (H+T) :=
  G.perturb (G.over (G.over g)) (fresh P).lift
    (G.markDir (fresh P) _ _ (flip_prev _) (G.markedClass P h (flip_next _) hh))

def timesDual : In G.odd H ⊗[ℂ] R →ₗ[ℂ] In G.odd H ⊗[ℂ] Ext P.extend.parity :=
  (mark P.extend.parity).lTensor _ ∘ₗ (mark P.parity).lTensor _

theorem timesDual_eq :
    G.timesDual P h = (LinearMap.mulLeft ℂ P.dual).lTensor _
      ((base P.extend.parity).toLinearMap.lTensor _ ((base P.parity).toLinearMap.lTensor _ h)) :=
  (P.dual_tensor h).symm

theorem timesDual_zero : G.timesDual P h = 0 ↔ h = 0 := by
  refine ⟨fun hz => ?_,fun hz => by rw [hz,map_zero]⟩
  have h' := congrArg (fun z => (coeff P.parity).lTensor (In G.odd H)
    ((coeff P.extend.parity).lTensor _ z)) hz
  simpa only [timesDual,LinearMap.comp_apply,coeff_mark_tensor,map_zero] using h'

theorem dualPerturb_val (hh : G.homogeneous P (H+T) h) :
    (G.dualPerturb P g h hh).val = (G.over (G.over g)).val + G.timesDual P h := rfl

theorem eta_dualPerturb (hh : G.homogeneous P (H+T) h) :
    (G.eta hd hG P.extend.extend (G.dualPerturb P g h hh)).val =
      (G.over (G.over (G.eta hd hG P g))).val + G.timesDual P (G.differential hd hG g h) := by
  rw [timesDual,LinearMap.comp_apply,G.differential_even hd hG P h g hh,
    ← G.markDir_val (fresh P) (flip_next _),mark_oppositePart,linearPart_val,eta_over,
    eta_over,add_sub_cancel]
  rfl

theorem dual_consistency (hg : G.eta hd hG P g = 0) (hh : G.homogeneous P (H+T) h)
    (L : ℝ) (hL : 0 < L) :
    G.defectVanishes P.extend.extend (G.dualPerturb P g h hh) hG hd L ↔
      G.differential hd hG g h = 0 := by
  rw [← G.consistency_at _ _ hG hd L hL,Subtype.ext_iff,eta_dualPerturb,hg,over_zero,
    over_zero,Submodule.coe_zero,zero_add,timesDual_zero]

theorem odd_consistency (hg : G.eta hd hG P g = 0) (hh : G.homogeneous P (H+T+1) h)
    (L : ℝ) (hL : 0 < L) :
    G.defectVanishes P.extend (G.oddPerturb P g h hh) hG hd L ↔
      G.differential hd hG g h = 0 := by
  rw [← G.consistency_at _ _ hG hd L hL,Subtype.ext_iff,eta_oddPerturb,hg,over_zero,
    Submodule.coe_zero,zero_add]
  refine ⟨fun hz => ?_,fun hz => by rw [hz,map_zero]⟩
  rw [← coeff_mark_tensor P.parity (G.differential hd hG g h),hz,map_zero]

end Operator.PairingData

end HTProof.Pairing
end
