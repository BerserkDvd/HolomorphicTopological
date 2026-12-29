module

public import HTProof.Fields.IntrinsicPlaneLast
public import HTProof.Fields.IntrinsicPlaneRow

/-!
# The insertion of an interaction into graphs on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. Let terms `z` of the coupling on the defect be at
all vertices but the last one, and let a word `y` on the defect with a coefficient `c` be at the
last vertex. The sum over the matchings at a positive scale (`insertDefect`) is then that of the
theory on the defect: the average `slotAverage` over the positions of `y`, with the product of the
coefficients of all words in their order and with their Koszul sign (`lastCoeff`, `plane_slot`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 200000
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

/-- If all outer terms belong to the coupling on the defect and the last vertex is on the defect,
all vertices are on the defect. -/
theorem all_extended : Oriented.extended ((Sum.inr : Y.Index → B.Index ⊕ Y.Index) ∘ z) True =
    Finset.univ := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [Oriented.extended,right_marks B Y z]

/-- The product of the coefficients of the outer terms is that of the theory on the defect. -/
theorem all_product : product B Y (Sum.inr ∘ z) =
    collect (degree (theory G.odd A r).odd ∘ (Y.word ∘ z)) (Y.parity ∘ z)
      (Y.coeff ∘ z) Finset.univ := by
  have he : degree (Sum.elim G.odd A.odd) ∘ input B Y (Sum.inr ∘ z) =
      degree (theory G.odd A r).odd ∘ (Y.word ∘ z) :=
    funext fun i => defect_degree G.odd A (Y.word (z i))
  rw [product,he]
  rfl

include hG hA in
/-- **The insertion of a word `y` on the defect** at the last vertex, for outer terms `z` which are
all on the defect, is the one in the theory on the defect. -/
theorem plane_slot (y : JetWord (Label ι κ r) h) (c : R) :
    insertDefect φ ψ B Y hc L (Sum.inr ∘ z) ht hL (Nat.succ_pos _)
        ((theory G.odd A r).wordClass y ⊗ₜ[ℂ] c) =
      (theory G.odd A r).slotAverage (test G.odd A φ ψ) P.hbar L (Y.word ∘ z) y
        ((theory G.odd A r).lastCoeff (Y.word ∘ z) (Y.parity ∘ z) (Y.coeff ∘ z) y c) := by
  erw [insertDefect,carry_tmul,defectMap_word G A _ P.hbar L _ _ _ ht hc hL (Nat.succ_pos _) _ y,last_cross,all_extended B Y z,all_product]
  have hd : (oddPlaces (Sum.elim G.odd A.odd) (defectWord y).label).card =
      degree (theory G.odd A r).odd y := defect_degree G.odd A y
  rw [hd,PairingData.lastCoeff,map_smul]
  exact congrArg (interchange (∑ i, Y.parity (z i)) (degree (theory G.odd A r).odd y) • ·)
    (plane_last G A φ ψ P.hbar L hc _ hG hA ht (Y.word ∘ z) y)

end HTProof.Pairing.Defect.Intrinsic.Volume
end
