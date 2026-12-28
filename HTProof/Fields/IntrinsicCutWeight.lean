module

public import HTProof.Fields.IntrinsicOrientedFactor
public import HTProof.Universal.IntrinsicAllCuts

/-!
# Isolating the orientation of the contracted polynomial

Section 7, F1 and D3. A tight connected collision contains an edge.
This lets us index the contraction by pairs of connected matchings
and move the orientation onto their Wick coefficients.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Graph.Defect.Intrinsic MvPolynomial
open scoped Classical
variable {n m h t r s k : ℕ} (D C : Finset (Fin (n+1))) (B : Graph (n+1) m) (E : Finset (Fin m))
  (q : Fin k → Fin m × Fin (h+r)) (he : E ⊆ B.edgeSet D) (hc : 0 < r+s)

def localOperator (t : ℕ) (he : E ⊆ B.edgeSet D) (hc : 0 < r+s) :
    MvPolynomial (B.InsertionVar C (h+r)) ℂ :=
  if hg : (B.induced C).Connected then
    if hd : (Graph.Defect.innerMarks D C).Nonempty then
      (Graph.Defect.vertexFactor h)⁻¹ •
        aeval (B.momentumOperator C) (markedPoly (Graph.Defect.innerMarks D C)
          (B.induced C) (innerSpecies B E C) (B.innerWord C q) t hg hd (inner_allowed D B E C he) hc)
    else if (B.induced C).Laman (h+r) (t+s) then
      (-1 : ℂ)^((h+r+(t+s))*(C.card-1)) • B.insertionPoly C (t+s) q
    else 0
  else 0

theorem tight_active (hg : B.Connected) (hi : (B.induced C).Connected) (hn : C.Nonempty)
    (ht : Graph.Defect.Intrinsic.tau D B E C h t r s = 0) : active C B := by
  refine ⟨hg,?_,hi⟩
  by_contra hz
  have ha := edge_bound _ hi
  have h0 := Finset.not_nonempty_iff_eq_empty.mp hz
  have h1 := Finset.card_pos.mpr hn
  rw [h0,Finset.card_empty] at ha
  have hi' : (C ∩ D).card ≤ C.card := Finset.card_le_card Finset.inter_subset_left
  have h2 : (C ∩ D).card - 1 = 0 := by omega
  simp [Graph.Defect.Intrinsic.tau,Graph.Defect.tau,Graph.tau,Graph.Defect.loss,
    ← edgeSet_card,h0,h2,show C.card = 1 by omega] at ht

theorem split_operator (hg : B.Connected) :
    cutOperator D B E C q t he hc =
      if active C B ∧ Graph.Defect.Intrinsic.tau D B E C h t r s = 0 then
        insertionOrientation D B E C h t r s • localOperator D C B E q t he hc
      else 0 := by
  unfold cutOperator
  split
  · rename_i hp
    rw [ite_eq_left (And.intro (tight_active D C B E hg hp.2.2 hp.2.1 hp.1) hp.1),
      localOperator,dite_eq_left hp.2.2]
    split
    · rw [smul_smul]
    split
    · rw [smul_smul]
    · rw [smul_zero]
  rename_i hp
  symm
  apply ite_eq_right
  rintro ⟨⟨_,⟨e,he⟩,hi⟩,ht⟩
  exact hp ⟨ht,⟨_,((B.mem_edgeSet C e).mp he).1⟩,hi⟩

end HTProof.Pairing.Defect.Intrinsic
end
