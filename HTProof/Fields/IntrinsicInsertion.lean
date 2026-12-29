module

public import HTProof.Fields.DefectActionDescent

/-!
# The variation of the action as a sum over graphs with one marked vertex

Layer F, for statement D8 of `SPEC.md`, section 7. Here `F` is any free theory without a defect. The
results are used for the theory on the defect. Let `x` be a coupling of this theory and `y` a
direction for it, of the opposite parity, with presentations `X` and `Y`. The derivative of the
effective action at the scale `L` in this direction is `F.actionVariation φ P x hF hd y L`. This is
`(-1)^(H+T+1)` times the coefficient of an odd parameter `θ`, written on the right, in the action of
`x + θ y`.

* `variation_eq`: it is the integral of `y` plus the sum `spectators φ X Y L` over the connected
  graphs in which one vertex carries `y` and the others carry `x`. There is at least one other
  vertex. In the names these other vertices are called spectators.
* `variation_add`: it is additive in the direction.
* `spectators_congr`: the sum over the graphs does not depend on the presentations.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
open Operator TensorProduct
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T : ℕ} {P : Parameters R} {F : PairingData ι H T}
  {x : F.SpaceAt P (H+T)} {y z : F.SpaceAt P (H+T+1)}
  (φ : TestField F.odd H T σ J) (X : Presentation F P (H+T) x)
  (Y : Presentation F P (H+T+1) y) (Z : Presentation F P (H+T+1) z)
  (hF : F.fields.Compatible) (hd : 0 < H+T) {L : ℝ}

/-- The sum over the connected graphs at the scale `L` in which one vertex carries the direction
with the presentation `Y` and `k+1` other vertices, with `k ≥ 0`, carry the coupling with the
presentation `X`. The factor is `1/(k+1)!`. -/
def spectators (L : ℝ) : Response σ R :=
  ∑ k ∈ Finset.range (P.extend.bound-2), (Nat.factorial (k+1) : ℂ)⁻¹ •
    ∑ e : Fin (k+1) → X.Index, ∑ i : Y.Index,
      F.slotAverage φ P.hbar L (X.word ∘ e) (Y.word i)
        (F.lastCoeff (X.word ∘ e) (X.parity ∘ e) (X.coeff ∘ e) (Y.word i) (Y.coeff i))

theorem spectators_sum (L : ℝ) :
    spectators φ X (Oriented.combine Y Z) L = spectators φ X Y L + spectators φ X Z L := by
  rw [spectators,spectators,spectators,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  erw [Fintype.sum_sum_type]
  rfl

/-- The variation of the action is the integral of the direction plus the sum over the graphs in
which the vertex with the direction is joined to other vertices. -/
theorem variation_eq (hL : 0 < L) :
    F.actionVariation φ P x hF hd y L =
      (F.integratedClass φ).rTensor R y.val + spectators φ X Y L :=
  F.actionVariation_sum φ P x hF hd y L hL X.word X.parity X.coeff Y.word Y.parity Y.coeff
    X.degree_eq X.mem X.homogeneous X.presents Y.degree_eq Y.homogeneous Y.presents

include X Y Z in
/-- **The variation of the action is additive in the direction.** -/
theorem variation_add (hL : 0 < L) :
    F.actionVariation φ P x hF hd (y+z) L =
      F.actionVariation φ P x hF hd y L + F.actionVariation φ P x hF hd z L := by
  rw [variation_eq φ X (Oriented.combine Y Z) hF hd hL,variation_eq φ X Y hF hd hL,
    variation_eq φ X Z hF hd hL,spectators_sum,Submodule.coe_add,map_add,add_add_add_comm]

/-- The sum over the graphs with one marked vertex depends only on the coupling and on the
direction, not on their presentations. -/
theorem spectators_congr (X' : Presentation F P (H+T) x) (Y' : Presentation F P (H+T+1) y)
    (hL : 0 < L) (hF : F.fields.Compatible) (hd : 0 < H+T) :
    spectators φ X Y L = spectators φ X' Y' L :=
  add_left_cancel ((variation_eq φ X Y hF hd hL).symm.trans (variation_eq φ X' Y' hF hd hL))

end HTProof.Pairing.Defect.Intrinsic
end
