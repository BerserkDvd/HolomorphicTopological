module

public import HTProof.Fields.IntrinsicSurvivor

/-!
# The contracted graphs as a sum over the inner matchings

Layer F, for statement D8 of `SPEC.md`, section 7. The sum `quotientSum` over the graphs with
vertices in the bulk and on the defect and over the proper subsets `C` of their vertices is written
as a sum over `C`, over the words at the vertices outside `C` and in `C`, and over the inner
matchings, which are the matchings of letters at the vertices in `C`. For each inner matching the
sum over the outer matchings of the letters which remain is a linear map of its coefficient
(`remaining` in `IntrinsicSurvivor.lean`).

* `physicalBlock` is the term of a set `C` and a choice of words, and `physicalSum` the sum of these
  terms.
* `quotient_physical`: `quotientSum`, with the signs `faceOrientation`, is `physicalSum`.
* `after_mc_physical`: so the anomaly at a zero of the vector field is `physicalSum` minus the
  insertions of the mixed part of the vector field into the theory on the defect.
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

/-- The contribution of the set `C` for the words chosen by `e`, as a sum over the inner matchings.
It is zero unless there are vertices in the bulk and on the defect. -/
def physicalBlock (C : Finset (Fin (n+1))) (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    Response σ R :=
  if (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty then
    remaining (marked e) C hc G A (ambientTest G A φ ψ) P.hbar
      (words B Y e) (parities B Y e) (coefficients B Y e) L
  else 0

/-- The sum of `physicalBlock` over the numbers of vertices `k+2`, with the factors `1/(k+2)!`, over
the proper subsets `C` and over the choices `x` of words outside `C` and `z` of words in `C`. -/
def physicalSum :=
  ∑ k ∈ Finset.range (P.bound-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ C ∈ Finset.univ.erase (Finset.univ : Finset (Fin (k+2))),
      ∑ x : Fin Cᶜ.card → B.Index ⊕ Y.Index, ∑ z : Fin C.card → B.Index ⊕ Y.Index,
        physicalBlock φ ψ B Y hc L C ((Taylor.splitTuple C).symm (x,z))

variable (hd : 0 < h+t)
include hd

/-- **The sum over the contracted graphs is a sum over the inner matchings**, for the signs
`faceOrientation`. -/
theorem quotient_physical :
    quotientSum φ ψ B Y (faceOrientation h t r s) hc L = physicalSum φ ψ B Y hc L := by
  rw [quotient_twoStage φ ψ B Y hc L hd,twoStage,physicalSum]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun z _ => ?_
  unfold block physicalBlock
  split
  · exact joined_remaining _ _ _ _ _ _ _ _ _ _ _ (tuple_confined G A B Y _)
  · rfl

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible)
  (Z : Presentation (theory G.odd A r) P (h+t+1)
    (mixedVector B Y (faceOrientation h t r s) hd hc))

/-- If the two equations hold, the anomaly is `physicalSum` minus the insertions of the mixed part
of the vector field. -/
theorem after_mc_physical (hL : 0 < L)
    (he : Equations B Y (faceOrientation h t r s) hG hA hd hc) :
    anomaly φ ψ B Y (faceOrientation h t r s) hG hA hd hc L =
      physicalSum φ ψ B Y hc L - insertions φ ψ B Y (faceOrientation h t r s) hd hc Z L := by
  rw [anomaly_mc_contractions φ ψ B Y _ hG hA hd hc Z hL he,
    quotient_physical φ ψ B Y hc L hd]

end HTProof.Pairing.Defect.Intrinsic
end
