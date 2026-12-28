module

public import HTProof.Fields.IntrinsicPlaneRow

/-!
# The on-shell anomaly is the sum of two pure defect comparisons
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 174000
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

def innerDifference (x : Fin n → B.Index ⊕ Y.Index) (hn : 0 < n) : Response σ R :=
  planeRow φ ψ B Y hc L x - insertDefect φ ψ B Y hc L x ht hL hn
    ((theory G.odd A r).eta ht (compatible G.odd A hA r) P δ).val

def innerResidual : Response σ R :=
  ∑ i ∈ Finset.range (P.bound-3), (Nat.factorial (i+1) : ℂ)⁻¹ •
    ∑ x : Fin (i+1) → B.Index ⊕ Y.Index, if (marked x)ᶜ.Nonempty then
      innerDifference φ ψ B Y hc L ht hL hA x (Nat.succ_pos _) else 0

def planeSpectators : Response σ R :=
  ∑ i ∈ Finset.range (P.bound-3), (Nat.factorial (i+1) : ℂ)⁻¹ •
    ∑ z : Fin (i+1) → Y.Index,
      insertDefect φ ψ B Y hc L (Sum.inr ∘ z) ht hL (Nat.succ_pos _)
        (mixedEta B Y (faceOrientation h t r s) hc)

variable (he : Equations B Y (faceOrientation h t r s) hG hA ht hc)
include he

theorem rectangle_mc :
    rectangle φ ψ B Y hc L = innerResidual φ ψ B Y hc L ht hL hA +
      planeSpectators φ ψ B Y hc L ht hL := by
  rw [rectangle_rows,innerResidual,planeSpectators,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := all_defect_sum (fun x : Fin (i+1) → B.Index ⊕ Y.Index =>
    insertDefect φ ψ B Y hc L x ht hL (Nat.succ_pos _) (mixedEta B Y (faceOrientation h t r s) hc))
  rw [← smul_add,← hh,← Finset.sum_add_distrib]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [row_mc φ ψ B Y hc L ht hL x (Nat.succ_pos _) hG hA he]
  by_cases hx : (marked x)ᶜ.Nonempty
  · rw [ite_eq_left hx,ite_eq_left hx,ite_eq_left hx,add_zero,innerDifference,
      defect_row_eq φ ψ B Y hc L x hx]
  · simp [hx]

theorem after_mc_plane
    (Z : Presentation (theory G.odd A r) P (h+t+1)
      (mixedVector B Y (faceOrientation h t r s) ht hc)) :
    anomaly φ ψ B Y (faceOrientation h t r s) hG hA ht hc L =
      innerResidual φ ψ B Y hc L ht hL hA +
        (planeSpectators φ ψ B Y hc L ht hL -
          insertions φ ψ B Y (faceOrientation h t r s) ht hc Z L) := by
  rw [after_mc_rectangle φ ψ B Y hc L hG hA ht hL Z he,
    rectangle_mc φ ψ B Y hc L ht hL hG hA he,add_sub_assoc]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
