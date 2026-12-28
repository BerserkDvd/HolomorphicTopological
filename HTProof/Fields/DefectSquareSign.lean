module

public import HTProof.Fields.DefectContractions
public import HTProof.Fields.DefectPhase

/-!
# The upper-face sign for the odd square

Section 7, D1. On the tight locus for the quotient graph the change from the
volume sign to the face sign differs from the corner sign by one
constant independent of the cut.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open MvPolynomial Graph Graph.Defect Operator TensorProduct Filter Topology
open scoped Classical
open Koszul JetWord
variable {n m k l h t r s : ℕ}

variable (D C : Finset (Fin n))

def globalPhase (h t r s : ℕ) : ℂ := (-1)^((h+r+(t+s))*(h+t+1))

theorem upper_adjust (L : ℝ) :
    adjustment (Upper.mk L) D h t r s =
      (-1 : ℂ)^((h+r+(t+s)-1)*(h+t)*D.card) := by
  change faceSign D h t r s * volumeSign D h t r s = _
  rw [faceSign,volumeSign,Nat.choose_succ_succ,Nat.choose_one_right,mul_add,pow_add]
  rw [mul_assoc,negOne_sq,mul_one]

theorem rim_degree : Rim.degree D C h t r s = ∑ i, profile (outerMarks D C) h t r s i := by
  rw [profile_card,Rim.degree,Finset.card_univ,Fintype.card_fin,Finset.compl_eq_univ_sdiff (outerMarks D C)]

theorem upper_phase (A : Graph n m) (L : ℝ) (hd : D.Nonempty) (hc : 0 < r+s)
    (ho : Graph.Defect.tau (outerMarks D C) (A.contract C) Finset.univ h t r s = 0) :
    adjustment (Upper.mk L) (outerMarks D C) h t r s =
      globalPhase h t r s * (-1 : ℂ)^Rim.degree D C h t r s := by
  have he : (outerMarks D C).Nonempty := hd.image _
  rw [upper_adjust,rim_degree,globalPhase]
  rcases Nat.even_or_odd (h+r+(t+s)-1) with hp|hp
  · have hh : Odd (h+r+(t+s)) := by
      obtain ⟨i,hi⟩ := hp
      exact ⟨i,by omega⟩
    rw [degree_count _ _ _ (by omega) ho,pow_add,((hp.mul_right _).mul_right _).neg_one_pow,
      (hp.mul_right _).neg_one_pow,one_mul,rootDegree,Finset.univ_inter,ite_eq_left he,
      add_zero,pow_mul,hh.neg_one_pow,negOne_sq]
  · have hh : Even (h+r+(t+s)) := by
      obtain ⟨i,hi⟩ := hp
      exact ⟨i+1,by omega⟩
    rw [profile_even _ _ hh,Finset.univ_inter,(hh.mul_right _).neg_one_pow,one_mul,
      mul_assoc,pow_mul,hp.neg_one_pow]


end HTProof.Pairing.Defect.Oriented
end
