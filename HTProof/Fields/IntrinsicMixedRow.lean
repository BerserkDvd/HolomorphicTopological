module

public import HTProof.Fields.IntrinsicMixedContract
public import HTProof.Fields.IntrinsicCutRectangle

/-!
# Mixed inner graphs insert the mixed part of the vector field

Layer F, for statement D8 of `SPEC.md`, section 7. The inner graphs are the graphs on a contracted
set of vertices. An inner graph is mixed if it has vertices in the bulk and on the defect. The words
`x` at the vertices outside the contracted set are fixed.

* `insertDefect` is the amplitude with an interaction on the defect at the last vertex and the words
  `x` at the other vertices, as a linear map of this interaction with coefficients in `R`.
* `mixedRow` is the sum of `contribution` over the choices of words in the contracted set which
  contain words of both kinds.
* `mixed_row_eq`: it is the value of `insertDefect` at the mixed part `mixedEta` of the vector
  field.
* `mixed_row_mc`: if the two equations hold, it is minus the value of `insertDefect` at eta of the
  theory on the defect.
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

/-- In the words of the two couplings the fields of the defect have no normal derivatives. -/
theorem input_valid :
    tensorJets (jets (input B Y x)) ∈ VariableSubset.permitted (JetsAllowed.valid h r (JetWord.labels (input B Y x))) := by
  have hw : WordSum.flatten ∘ (WordSum.letter B Y ∘ x) = input B Y x := by
    funext i
    simp only [input,Function.comp_apply]
    cases x i <;> rfl
  rw [← hw]
  exact JetsAllowed.input_mem _

/-- **The insertion of an interaction on the defect**: the sum over the connected graphs at the
scale `L` with this interaction at the last vertex and the words of the choice `x` at the other
vertices. It is a linear map of the interaction with coefficients in `R`. -/
def insertDefect (ht : 0 < h+t) (hL : 0 < L) (hn : 0 < n) :
    Local G.odd A r ⊗[ℂ] R →ₗ[ℂ] Response σ R :=
  LoopPolynomial.carry (defectMap G A (ambientTest G A φ ψ) P.hbar L (Oriented.extended x True)
    (input B Y x) (Marked.crossed (∑ i, charges B Y x i) (product B Y x)) ht hc hL hn
    ⟨Fin.last _,by simp⟩)

/-- For one choice `y` of words the insertion of the term `etaTuple` of the vector field is
`contribution`, if `y` contains words of both kinds. -/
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

/-- The sum of the contributions of the words `x` outside the contracted set, over the choices of
words in the set which contain words of both kinds. -/
def mixedRow : Response σ R :=
  ∑ j ∈ Finset.range (P.bound-2), (Nat.factorial (j+2) : ℂ)⁻¹ •
    ∑ y : Fin (j+2) → B.Index ⊕ Y.Index,
      if (marked y).Nonempty ∧ (marked y)ᶜ.Nonempty then contribution φ ψ B Y hc L x y else 0

/-- **The mixed inner graphs insert the mixed part of the vector field.** -/
theorem mixed_row_eq :
    mixedRow φ ψ B Y hc L x =
      insertDefect φ ψ B Y hc L x ht hL hn (mixedEta B Y (faceOrientation h t r s) hc) := by
  simp only [mixedRow,mixedEta,etaOrder,map_sum,map_smul,
    insert_mixed_tuple φ ψ B Y hc L ht hL x hn]

/-- If the two equations hold, the mixed inner graphs insert minus eta of the theory on the
defect. -/
theorem mixed_row_mc (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (he : Equations B Y (faceOrientation h t r s) hG hA ht hc) :
    mixedRow φ ψ B Y hc L x =
      -(insertDefect φ ψ B Y hc L x ht hL hn
        ((theory G.odd A r).eta ht (compatible G.odd A hA r) P δ).val) := by
  rw [mixed_row_eq φ ψ B Y hc L ht hL x hn,eq_neg_of_add_eq_zero_right he.2,map_neg]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
