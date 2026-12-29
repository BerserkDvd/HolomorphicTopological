module

public import HTProof.Fields.IntrinsicJoinedCuts
public import HTProof.Fields.IntrinsicContractions
public import HTProof.Fields.IntrinsicTarget
public import HTProof.Fields.TaylorCuts

/-!
# Proper subsets of vertices and pairs of tuples of terms

Layer F, for statement D8 of `SPEC.md`, section 7. The vertices of a graph carry a tuple of terms of
the bulk coupling and of the coupling on the defect. For a proper subset `C` of the vertices this
tuple is a pair of tuples: the terms at the vertices outside `C` and those at the vertices in `C`.
So the contributions `quotientSum` of the proper subsets to the anomaly are a sum over `C`, over
pairs of tuples and over pairs of matchings (`twoStage`, `quotient_twoStage`). In each term the
graph on `C` has the sign of its boundary terms and the contracted graph has the sign of its
amplitude (`joinedBlock`).

If both equations of the theory hold, the anomaly is `twoStage` minus `insertions`
(`after_mc_twoStage`). Here `insertions` is the sum over the graphs of the theory on the defect with
at least two vertices, one of which carries the mixed part of the vector field, that is, the sum
over the tight graphs with bulk and defect vertices. The signs of the graphs are those of
`faceOrientation`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
open Operator TensorProduct Filter Topology
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (hc : 0 < r+s) (L : ℝ)

open Koszul JetWord

variable {n : ℕ} (e : Fin (n+1) → B.Index ⊕ Y.Index)

/-- The words at the vertices for a tuple `e` of terms of the two couplings. -/
abbrev words := Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ e

/-- The parities of the coefficients of a tuple of terms. -/
abbrev parities := Sum.elim B.parity Y.parity ∘ e

/-- The coefficients of a tuple of terms. -/
abbrev coefficients := Sum.elim B.coeff Y.coeff ∘ e

/-- The coefficients of a tuple of terms commute up to the signs given by their parities. -/
theorem super : SuperCommutes (parities B Y e) (coefficients B Y e) :=
  P.tuple_super B.homogeneous Y.homogeneous e

/-- The contribution of the subset `C` of vertices for the tuple `e` of terms, summed over pairs of
matchings. It is zero if the vertices are all in the bulk or all on the defect. -/
def block (C : Finset (Fin (n+1))) (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    Response σ R :=
  if (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty then
    joinedBlock (marked e) C hc G A (ambientTest G A φ ψ) P.hbar
      (words B Y e) (parities B Y e) (coefficients B Y e) L
  else 0

/-- The contributions of all proper subsets `C` of vertices, summed over the numbers `k+2` of
vertices, with the factor `1/(k+2)!`, and over pairs of tuples of terms: the terms `x` are at the
vertices outside `C` and the terms `z` at those in `C`. -/
def twoStage :=
  ∑ k ∈ Finset.range (P.bound-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ C ∈ Finset.univ.erase (Finset.univ : Finset (Fin (k+2))),
      ∑ x : Fin Cᶜ.card → B.Index ⊕ Y.Index, ∑ z : Fin C.card → B.Index ⊕ Y.Index,
        block φ ψ B Y hc L C ((Taylor.splitTuple C).symm (x,z))

variable (hd : 0 < h+t)
include hd

/-- The contributions of the proper subsets of vertices to the anomaly for one tuple of terms. -/
theorem tuple_cuts :
    evaluate hc L (tuple φ ψ B Y (faceOrientation h t r s) e) =
      ∑ C ∈ Finset.univ.erase Finset.univ, block φ ψ B Y hc L C e := by
  unfold tuple
  split
  · rename_i hm
    rw [matching_cuts]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [block,ite_eq_left hm]
    exact signed_nested (marked e) C hc G A (ambientTest G A φ ψ) P.hbar (words B Y e)
      (parities B Y e) (coefficients B Y e) L hd (tuple_profile B Y e) (super B Y e) P.central
  · rename_i hm
    simp only [block,hm,↓reduceIte,map_zero,Finset.sum_const_zero]

/-- **The contributions of the proper subsets of vertices to the anomaly** are the sum over pairs of
tuples of terms. -/
theorem quotient_twoStage :
    quotientSum φ ψ B Y (faceOrientation h t r s) hc L = twoStage φ ψ B Y hc L := by
  change evaluate hc L (expansion φ ψ B Y (faceOrientation h t r s) P.bound) = _
  simp only [expansion,order,twoStage,map_sum,map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
  simp_rw [tuple_cuts φ ψ B Y hc L _ hd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← (Taylor.splitTuple C).symm.sum_comp (block φ ψ B Y hc L C),Fintype.sum_prod_type]

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible)
  (Z : Presentation (theory G.odd A r) P (h+t+1)
    (mixedVector B Y (faceOrientation h t r s) hd hc))

/-- If both equations of the theory hold, the anomaly at the scale `L` is the sum over pairs of
tuples minus the sum over the graphs of the theory on the defect in which one vertex carries the
mixed part of the vector field. -/
theorem after_mc_twoStage (hL : 0 < L)
    (he : Equations B Y (faceOrientation h t r s) hG hA hd hc) :
    anomaly φ ψ B Y (faceOrientation h t r s) hG hA hd hc L =
      twoStage φ ψ B Y hc L - insertions φ ψ B Y (faceOrientation h t r s) hd hc Z L := by
  rw [anomaly_mc_contractions φ ψ B Y _ hG hA hd hc Z hL he,
    quotient_twoStage φ ψ B Y hc L hd]

end HTProof.Pairing.Defect.Intrinsic
end
