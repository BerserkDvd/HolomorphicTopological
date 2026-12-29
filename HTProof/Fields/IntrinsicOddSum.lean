module

public import HTProof.Fields.IntrinsicOddSlots
public import HTProof.Fields.DefectOddSum

/-!
# The derivative of the action of the mixed graphs in an odd direction

Layer F, for statement D8 of `SPEC.md`, section 7. Let `a` be an interaction in the bulk and `d` an
interaction on the defect.

* `properValue` is a sum over the mixed graphs, that is, the connected graphs with vertices in the
  bulk and on the defect, at the scale `L`. One vertex carries `a` or `d`, and the other vertices,
  at least one, carry the couplings.
* `proper_shift`: let `(z, w)` be a direction with coefficients in the square of the ideal. The
  coefficient of `θ` in the action of the mixed graphs at `(g + θ z, δ + θ w)`, times
  `(-1)^(h+r+(t+s)+1)`, is `properValue` at `z` and `(-1)^(r+s) w`. The action has the signs
  `volumeOrientation`.

`odd_order` is the statement for a fixed number of vertices. By `tail_zero` the terms with the
largest number of vertices are zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 240000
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

open OddExtension Function
open Oriented (shift extended marks_last)
variable {z : G.SpaceAt P (h+r+(t+s)+1)}
  {w : (theory G.odd A r).SpaceAt P (h+t+1)}
  (Z : Presentation G P (h+r+(t+s)+1) z)
  (W : Presentation (theory G.odd A r) P (h+t+1) w)


/-- **The sum over the mixed graphs with one marked vertex**, which carries the interaction `a` in
the bulk or `d` on the defect. The other `i+1` vertices carry the couplings with the presentations
`B` and `Y`, with the factor `1/(i+1)!`. -/
def properValue (ht : 0 < h+t) (hL : 0 < L) (a : In G.odd (h+r) ⊗[ℂ] R)
    (d : Local G.odd A r ⊗[ℂ] R) : Response σ R :=
  ∑ i ∈ Finset.range (P.bound-3), (Nat.factorial (i+1) : ℂ)⁻¹ •
    ∑ x : Fin (i+1) → B.Index ⊕ Y.Index,
      (insertBulk φ ψ B Y hc L x ht hL (Nat.succ_pos _) a +
        insertMarked φ ψ B Y hc L x ht hL d)

include hG hA in
/-- The sum over the words of the directions at the last vertex, for fixed words `x` of the
couplings at the other vertices. -/
theorem selected_sum (x : Fin (n+1) → B.Index ⊕ Y.Index) :
    (-1 : ℂ)^(h+r+(t+s)+1) • ∑ y : Z.Index ⊕ W.Index, picked φ ψ B Y L Z W (tagged x y) =
      insertBulk φ ψ B Y hc L x ht hL (Nat.succ_pos _) z.val +
      insertMarked φ ψ B Y hc L x ht hL ((-1 : ℂ)^(r+s) • w.val) := by
  rw [Fintype.sum_sum_type,← Z.presents,← W.presents]
  erw [map_smul (insertMarked φ ψ B Y hc L x ht hL)]
  simp only [picked_bulk φ ψ B Y hc L ht hL hG hA Z W,picked_defect φ ψ B Y hc L ht hL hG hA Z W,
    ← Finset.smul_sum,smul_add,smul_smul,negOne_sq,one_smul,Oriented.sign_product,
    PairingData.present,map_sum,PairingData.wordClass]

include hG hA in
/-- The coefficient of `θ` for `k+2` vertices. -/
theorem odd_order (k : ℕ) :
    (-1 : ℂ)^(h+r+(t+s)+1) • ((Nat.factorial (k+2) : ℂ)⁻¹ •
      ∑ e : Fin (k+2) → (shift B Z).Index ⊕ (shift Y W).Index,
        (coeff P.parity).lTensor _ (value φ ψ (shift B Z) (shift Y W) L e)) =
      (Nat.factorial (k+1) : ℂ)⁻¹ • ∑ x : Fin (k+1) → B.Index ⊕ Y.Index,
        (insertBulk φ ψ B Y hc L x ht hL (Nat.succ_pos _) z.val +
          insertMarked φ ψ B Y hc L x ht hL ((-1 : ℂ)^(r+s) • w.val)) := by
  rw [select_one φ ψ B Y L ht hG hA Z W,Nat.factorial_succ (k+1),Nat.cast_mul,mul_inv_rev,
    smul_smul ((_ * _) : ℂ),mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),mul_one,
    smul_comm]
  refine congrArg ((Nat.factorial (k+1) : ℂ)⁻¹ • ·) ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => selected_sum φ ψ B Y hc L ht hL hG hA Z W x

variable (hz : ∀ i, Z.coeff i ∈ P.ideal^2) (hw : ∀ i, W.coeff i ∈ P.ideal^2)
include hz hw

/-- If the coefficients of the directions are in the square of the ideal, the coefficient of `θ`
vanishes for at least `P.bound - 1` vertices. -/
theorem tail_zero (k : ℕ) (hk : P.bound ≤ k+3) :
    ∑ e : Fin (k+2) → (shift B Z).Index ⊕ (shift Y W).Index,
        (coeff P.parity).lTensor _ (value φ ψ (shift B Z) (shift Y W) L e) = 0 := by
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin (k+2))) (exchange B Y Z W)).sum_comp]
  exact Finset.sum_eq_zero fun e _ => picked_zero φ ψ B Y L Z W e (.inr ⟨hz,hw,hk⟩)

include hG hA in
/-- **The derivative of the action of the mixed graphs in the direction `(z, w)`**, whose
coefficients are in the square of the ideal, is up to signs the sum over the mixed graphs with one
marked vertex, which carries the direction. -/
theorem proper_shift :
    (-1 : ℂ)^(h+r+(t+s)+1) • (coeff P.parity).lTensor _
      ((expansion φ ψ (shift B Z) (shift Y W) (volumeOrientation h t r s) P.extend.bound).effective L) =
    properValue φ ψ B Y hc L ht hL z.val ((-1 : ℂ)^(r+s) • w.val) := by
  rw [volume_value,map_sum,Finset.smul_sum]
  unfold properValue
  have hsub : P.bound-3 ≤ P.extend.bound-2 := by change _ ≤ P.bound+1-2; omega
  refine Eq.trans (Finset.sum_subset (Finset.range_mono hsub) ?_).symm ?_
  · intro k _ hk
    rw [Finset.mem_range] at hk
    rw [map_smul,map_sum,tail_zero φ ψ B Y L Z W hz hw k (by omega),smul_zero,smul_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,map_sum,odd_order φ ψ B Y hc L ht hL hG hA Z W]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
