module

public import HTProof.Fields.IntrinsicExterior
public import HTProof.Fields.IntrinsicSelected

/-!
# The anomaly at a zero of the vector field as a sum over tight graphs

Layer F, for statement D8 of `SPEC.md`, section 7. The contribution of a proper subset `C` of the
vertices to the anomaly is a sum over pairs of matchings. The first one gives a graph on `C`, and
the second one gives a graph in which `C` is contracted to one vertex. In `selectedSum` only the
pairs occur for which the first graph is tight and the second one has `τ ≥ 0` for every set of
vertices which contains an edge. This is the whole contribution of all `C` (`quotient_selected`).
The signs are those of `faceOrientation`.

The mixed part of the vector field is the sum over the tight graphs with bulk and defect vertices.
Let `insertions` be the sum over the graphs of the theory on the defect with at least two vertices,
one of which carries this mixed part.

* `after_mc_selected`: if both equations of the theory hold, the anomaly at the scale `L` is
  `selectedSum` minus `insertions`.
* `consistency_selected_iff`: the anomaly is zero for all test fields and scales if and only if both
  equations hold and `selectedSum = insertions` for all test fields and scales.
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

/-- The contribution of the subset `C` of vertices for the tuple `e` of terms of the two couplings,
summed over the pairs of matchings which contribute. It is zero if the vertices are all in the bulk
or all on the defect. -/
def selectedBlock (C : Finset (Fin (n+1))) (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    Response σ R :=
  if (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty then
    selected (marked e) C hc G A (ambientTest G A φ ψ) P.hbar
      (words B Y e) (parities B Y e) (coefficients B Y e) L
  else 0

/-- The contributions of all proper subsets `C` of vertices, summed over the numbers `k+2` of
vertices, with the factor `1/(k+2)!`, and over pairs of tuples of terms: the terms `x` are at the
vertices outside `C` and the terms `z` at those in `C`. -/
def selectedSum :=
  ∑ k ∈ Finset.range (P.bound-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ C ∈ Finset.univ.erase (Finset.univ : Finset (Fin (k+2))),
      ∑ x : Fin Cᶜ.card → B.Index ⊕ Y.Index, ∑ z : Fin C.card → B.Index ⊕ Y.Index,
        selectedBlock φ ψ B Y hc L C ((Taylor.splitTuple C).symm (x,z))

variable (hd : 0 < h+t)
include hd

/-- The contributions of the proper subsets of vertices to the anomaly are the sum over the pairs of
matchings which contribute. -/
theorem quotient_selected :
    quotientSum φ ψ B Y (faceOrientation h t r s) hc L = selectedSum φ ψ B Y hc L := by
  rw [quotient_physical φ ψ B Y hc L hd,physicalSum,selectedSum]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun z _ => ?_
  unfold physicalBlock selectedBlock
  split
  · exact remaining_selected _ _ _ _ _ _ _ _ _ _ _ (tuple_confined G A B Y _)
  · rfl

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible)
  (Z : Presentation (theory G.odd A r) P (h+t+1)
    (mixedVector B Y (faceOrientation h t r s) hd hc))

/-- **The anomaly at a zero of the vector field** is the sum `selectedSum` over tight inner graphs
minus the sum over the graphs of the theory on the defect in which one vertex carries the mixed part
of the vector field. -/
theorem after_mc_selected (hL : 0 < L)
    (he : Equations B Y (faceOrientation h t r s) hG hA hd hc) :
    anomaly φ ψ B Y (faceOrientation h t r s) hG hA hd hc L =
      selectedSum φ ψ B Y hc L - insertions φ ψ B Y (faceOrientation h t r s) hd hc Z L := by
  rw [anomaly_mc_contractions φ ψ B Y _ hG hA hd hc Z hL he,
    quotient_selected φ ψ B Y hc L hd]

/-- **The anomaly vanishes for all test fields and all scales** if and only if both equations hold
and the two sums in `after_mc_selected` agree. -/
theorem consistency_selected_iff :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
      (L : ℝ), 0 < L → anomaly φ ψ B Y (faceOrientation h t r s) hG hA hd hc L = 0) ↔
    Equations B Y (faceOrientation h t r s) hG hA hd hc ∧
      ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
        (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
        (L : ℝ), 0 < L →
          selectedSum φ ψ B Y hc L = insertions φ ψ B Y (faceOrientation h t r s) hd hc Z L := by
  rw [consistency_contractions_iff B Y _ hG hA hd hc Z]
  simp_rw [quotient_selected _ _ B Y hc _ hd]

end HTProof.Pairing.Defect.Intrinsic
end
