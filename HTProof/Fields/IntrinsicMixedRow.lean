module

public import HTProof.Fields.IntrinsicMixedContract
public import HTProof.Fields.IntrinsicCutRectangle

/-!
# Summing every mixed inner cluster gives one insertion of the mixed MC class
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 190000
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

theorem input_valid :
    tensorJets (jets (input B Y x)) ∈ JetsAllowed.permitted (JetsAllowed.valid h r (JetWord.labels (input B Y x))) := by
  have hw : WordSum.flatten ∘ (WordSum.letter B Y ∘ x) = input B Y x := by
    funext i
    simp only [input,Function.comp_apply]
    cases x i <;> rfl
  rw [← hw]
  exact JetsAllowed.input_mem _

def insertDefect (ht : 0 < h+t) (hL : 0 < L) (hn : 0 < n) :
    Local G.odd A r ⊗[ℂ] R →ₗ[ℂ] Response σ R :=
  LoopPolynomial.carry (defectMap G A (ambientTest G A φ ψ) P.hbar L (Oriented.extended x True)
    (input B Y x) (Marked.crossed (∑ i, charges B Y x i) (product B Y x)) ht hc hL hn
    ⟨Fin.last _,by simp⟩)

theorem insert_mixed_tuple :
    insertDefect φ ψ B Y hc L x ht hL hn (etaTuple B Y (faceOrientation h t r s) hc y) =
      if (marked y).Nonempty ∧ (marked y)ᶜ.Nonempty then contribution φ ψ B Y hc L x y else 0 := by
  rw [etaTuple]
  split
  · rename_i he
    have hh : isMixed x y := ⟨.inr he.1,.inr he.2⟩
    rw [contribution,ite_eq_left hh,show (marked y).Nonempty = True from eq_true he.1]
    exact mixed_contract G A _ P.hbar L _ _ ht hc hL hn ⟨Fin.last _,by simp⟩
      _ _ (marked y) (input B Y y) (charges B Y y) (Sum.elim B.coeff Y.coeff ∘ y)
      he.1 he.2 (tuple_profile B Y y) (tuple_confined G A B Y y) (input_valid B Y y)
  · rw [map_zero]

def mixedRow : Response σ R :=
  ∑ j ∈ Finset.range (P.bound-2), (Nat.factorial (j+2) : ℂ)⁻¹ •
    ∑ y : Fin (j+2) → B.Index ⊕ Y.Index,
      if (marked y).Nonempty ∧ (marked y)ᶜ.Nonempty then contribution φ ψ B Y hc L x y else 0

theorem mixed_row_eq :
    mixedRow φ ψ B Y hc L x =
      insertDefect φ ψ B Y hc L x ht hL hn (mixedEta B Y (faceOrientation h t r s) hc) := by
  simp only [mixedRow,mixedEta,etaOrder,map_sum,map_smul,
    insert_mixed_tuple φ ψ B Y hc L ht hL x hn]

theorem mixed_row_mc (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (he : Equations B Y (faceOrientation h t r s) hG hA ht hc) :
    mixedRow φ ψ B Y hc L x =
      -(insertDefect φ ψ B Y hc L x ht hL hn
        ((theory G.odd A r).eta ht (compatible G.odd A hA r) P δ).val) := by
  rw [mixed_row_eq φ ψ B Y hc L ht hL x hn,eq_neg_of_add_eq_zero_right he.2,map_neg]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
