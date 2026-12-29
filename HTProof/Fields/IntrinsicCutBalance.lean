module

public import HTProof.Fields.IntrinsicPlaneCancellation
public import HTProof.Fields.IntrinsicPlaneSlot

/-!
# The contracted graphs at a zero of the vector field

Layer F, for statement D8 of `SPEC.md`, section 7. The mixed part `mixedEta` of the vector field is
the sum over the tight graphs with vertices in the bulk and on the defect. `planeSpectators` is the
sum over the graphs with this mixed part at the last vertex and words on the defect at all other
vertices.

* `plane_spectators`: it is `insertions`, the sum over the graphs of the theory on the defect in
  which one vertex carries the mixed part of the vector field. The two sums have different bounds
  for the number of vertices, but the additional terms are zero (`plane_tail`).
* `cut_balance`: if the two equations hold, the sum `selectedSum` over the contracted graphs is
  equal to `insertions`. The anomaly is the difference of the two (`after_mc_selected`), so it is
  zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 195000
open Operator TensorProduct Filter Topology
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (hc : 0 < r+s) (L : ℝ)

open Koszul JetWord Graph LoopPolynomial

variable (ht : 0 < h+t) (hL : 0 < L) (hG : G.fields.Compatible) (hA : A.fields.Compatible)
  (z : Fin (n+1) → Y.Index)

variable (Z : Presentation (theory G.odd A r) P (h+t+1)
    (mixedVector B Y (faceOrientation h t r s) ht hc))

/-- With at least `P.bound - 2` words on the defect at the other vertices the insertion of the mixed
part of the vector field is zero. -/
theorem plane_tail (hn : P.bound-3 ≤ n) :
    insertDefect φ ψ B Y hc L (Sum.inr ∘ z) ht hL (Nat.succ_pos _)
        (mixedEta B Y (faceOrientation h t r s) hc) = 0 := by
  rw [← mixed_row_eq φ ψ B Y hc L ht hL _ (Nat.succ_pos _),mixedRow]
  refine Finset.sum_eq_zero fun j _ => ?_
  suffices hz : ∀ y : Fin (j+2) → B.Index ⊕ Y.Index,
      contribution φ ψ B Y hc L (Sum.inr ∘ z) y = 0 by simp [hz]
  exact fun y => contribution_large φ ψ B Y hc L _ y (by omega)

include hG hA in
/-- The insertions of the mixed part of the vector field with words on the defect at all other
vertices are the sum `insertions` of the theory on the defect. -/
theorem plane_spectators :
    planeSpectators φ ψ B Y hc L ht hL =
      insertions φ ψ B Y (faceOrientation h t r s) ht hc Z L := by
  rw [planeSpectators,insertions,spectators]
  let f := fun i => (Nat.factorial (i+1) : ℂ)⁻¹ •
    ∑ z : Fin (i+1) → Y.Index,
      insertDefect φ ψ B Y hc L (Sum.inr ∘ z) ht hL (Nat.succ_pos _)
        (mixedEta B Y (faceOrientation h t r s) hc)
  have hr : Finset.range (P.bound-3) ⊆ Finset.range (P.extend.bound-2) := by
    apply Finset.range_mono
    change P.bound-3 ≤ P.bound+1-2
    omega
  trans ∑ i ∈ Finset.range (P.extend.bound-2), f i
  · apply Finset.sum_subset hr
    intro i _ hi
    have hn := Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)
    simp only [plane_tail φ ψ B Y hc L ht hL _ hn,Finset.sum_const_zero,smul_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  have he : mixedEta B Y (faceOrientation h t r s) hc =
      ∑ j, (theory G.odd A r).wordClass (Z.word j) ⊗ₜ[ℂ] Z.coeff j := Z.presents.symm
  rw [he,map_sum]
  exact Finset.sum_congr rfl fun j _ => plane_slot φ ψ B Y hc L ht hL hG hA e (Z.word j) (Z.coeff j)

include hL hG hA in
/-- **If the two equations hold, the contracted graphs are balanced**: their sum is the sum of the
insertions of the mixed part of the vector field into the theory on the defect. -/
theorem cut_balance (he : Equations B Y (faceOrientation h t r s) hG hA ht hc) :
    selectedSum φ ψ B Y hc L =
      insertions φ ψ B Y (faceOrientation h t r s) ht hc Z L :=
  (selected_plane φ ψ B Y hc L ht hL hA hG he).trans
    (plane_spectators φ ψ B Y hc L ht hL hG hA Z)

end HTProof.Pairing.Defect.Intrinsic.Volume
end
