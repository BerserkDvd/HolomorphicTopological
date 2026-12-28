module

public import HTProof.Fields.IntrinsicBulkRow

/-!
# On-shell reduction to the two autonomous defect comparisons
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 170000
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

variable (ht : 0 < h+t) (hL : 0 < L) (x : Fin n → B.Index ⊕ Y.Index)
  (hn : 0 < n) (y : Fin (k+1) → B.Index ⊕ Y.Index)


def defectRow : Response σ R :=
  ∑ j ∈ Finset.range (P.bound-2), (Nat.factorial (j+2) : ℂ)⁻¹ •
    ∑ y : Fin (j+2) → B.Index ⊕ Y.Index,
      if (marked y).Nonempty ∧ ¬ (marked y)ᶜ.Nonempty then contribution φ ψ B Y hc L x y else 0

theorem defectRow_zero (hx : ¬ (marked x)ᶜ.Nonempty) : defectRow φ ψ B Y hc L x = 0 := by
  unfold defectRow
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun z _ => ?_
  split
  · rename_i hz
    simp [contribution,isMixed,hx,hz.2]
  · exact smul_zero _

def row : Response σ R :=
  ∑ j ∈ Finset.range (P.bound-2), (Nat.factorial (j+2) : ℂ)⁻¹ •
    ∑ y : Fin (j+2) → B.Index ⊕ Y.Index, contribution φ ψ B Y hc L x y

theorem row_split :
    row φ ψ B Y hc L x =
      bulkRow φ ψ B Y hc L x + mixedRow φ ψ B Y hc L x + defectRow φ ψ B Y hc L x := by
  simp only [row,bulkRow,mixedRow,defectRow,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add,← smul_add,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun z _ => ?_)
  by_cases h : (marked z).Nonempty <;> by_cases k : (marked z)ᶜ.Nonempty <;> simp [h,k]

theorem rectangle_rows :
    rectangle φ ψ B Y hc L =
      ∑ i ∈ Finset.range (P.bound-3), (Nat.factorial (i+1) : ℂ)⁻¹ •
        ∑ x : Fin (i+1) → B.Index ⊕ Y.Index, row φ ψ B Y hc L x := by
  rw [rectangle]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum]
  simp only [row,Finset.smul_sum]
  exact Finset.sum_comm

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible)
  (he : Equations B Y (faceOrientation h t r s) hG hA ht hc)

include hL hn he in
theorem row_mc :
    row φ ψ B Y hc L x =
      if (marked x)ᶜ.Nonempty then
        defectRow φ ψ B Y hc L x - insertDefect φ ψ B Y hc L x ht hL hn
          ((theory G.odd A r).eta ht (compatible G.odd A hA r) P δ).val
      else insertDefect φ ψ B Y hc L x ht hL hn (mixedEta B Y (faceOrientation h t r s) hc) := by
  rw [row_split,bulk_row_mc φ ψ B Y hc L ht hL x hn hG hA he,zero_add]
  split
  · rw [mixed_row_mc φ ψ B Y hc L ht hL x hn hG hA he,add_comm,sub_eq_add_neg]
  · rw [defectRow_zero _ _ _ _ _ _ _ (by assumption),add_zero,mixed_row_eq φ ψ B Y hc L ht hL x hn]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
