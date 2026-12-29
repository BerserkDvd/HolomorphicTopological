module

public import HTProof.Fields.DefectContractions
public import HTProof.Fields.DefectPhase

/-!
# The sign of the contracted graph for its upper faces

Layer F, for statement D1 of `SPEC.md` with a defect (section 7). Let the bulk have the dimension
`d = h+r+t+s` and the defect the dimension `p = h+t`. The sum over the graphs for the vector field
has the sign `faceSign`. If a set `C` of vertices is contracted and the upper faces of the
contracted graph are taken, the factor `adjustment` replaces the sign `volumeSign` of this graph by
`faceSign`. In the quadratic identity for a graph (`DefectJacobiGraph.lean`) the term of `C` has
instead the sign given by the number `Rim.degree` of the differentials of the positions of the
contracted graph. The two signs differ by `globalPhase`, which does not depend on `C`, if `τ = 0`
for the contracted graph (`upper_phase`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open MvPolynomial Graph Graph.Defect Operator TensorProduct Filter Topology
open scoped Classical
open Koszul JetWord
variable {n m k l h t r s : ℕ}

variable (D C : Finset (Fin n))

/-- The sign `(-1)^(d(p+1))` for a bulk of dimension `d` and a defect of dimension `p`. -/
def globalPhase (h t r s : ℕ) : ℂ := (-1)^((h+r+(t+s))*(h+t+1))

/-- The factor `adjustment` for the upper faces is `(-1)^((d-1) p a)` for a graph with `a` vertices
on the defect. -/
theorem upper_adjust (L : ℝ) :
    adjustment (Upper.mk L) D h t r s =
      (-1 : ℂ)^((h+r+(t+s)-1)*(h+t)*D.card) := by
  change faceSign D h t r s * volumeSign D h t r s = _
  rw [faceSign,volumeSign,Nat.choose_succ_succ,Nat.choose_one_right,mul_add,pow_add]
  rw [mul_assoc,negOne_sq,mul_one]

/-- The number of the differentials of the positions of the contracted graph is the sum of the
dimensions of the planes of its vertices. -/
theorem rim_degree : Rim.degree D C h t r s = ∑ i, width (outerMarks D C) h t r s i := by
  rw [width_sum,Rim.degree,Finset.card_univ,Fintype.card_fin,
    Finset.compl_eq_univ_sdiff (outerMarks D C)]

/-- **The two signs of a contracted graph with `τ = 0`** differ by the sign `globalPhase`, which is
the same for all sets `C`. -/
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
