module

public import HTProof.Fields.DefectSquareTrace
public import HTProof.Fields.DefectWardSum

/-!
# The upper faces of the contracted graphs in terms of the vector field

Layer F, for statement D1 of `SPEC.md` with a defect (section 7). Take the sum `traced` over the
upper faces of the contracted graphs, for all graphs with a vertex on the defect and with the sign
`faceSign`. The sum over the words at the contracted vertices gives the two components of the vector
field, `η(g)` in the bulk and `eta` on the defect. So the result is the function `properValue` of
`DefectWardSum.lean` at the two components, for a scale of the type `Graph.Defect.Upper`
(`trace_classes`). The words at the other vertices can be in the bulk or on the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open MvPolynomial Graph Graph.Defect Operator TensorProduct Filter Topology
open scoped Classical
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s)

open Koszul JetWord LoopPolynomial
variable {n k : ℕ} {L : ℝ} (hL : 0 < L)

/-- The sum over the upper faces of the contracted graphs is a sum over the proper subsets `C` of
the vertices, the words outside `C` and the words in `C`. -/
theorem trace_blocks (b : ℕ) :
    Series.eval (fun d => traced hc d L) (faces φ B Y b) =
    ∑ k ∈ Finset.range (b-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
      ∑ C ∈ Finset.univ.erase (Finset.univ : Finset (Fin (k+2))),
        ∑ x : Fin Cᶜ.card → B.Index ⊕ Y.Index, ∑ z : Fin C.card → B.Index ⊕ Y.Index,
          block φ B Y hc (Upper.mk L) C ((Taylor.splitTuple C).symm (x,z)) := by
  simp only [faces,weighted,map_sum,map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
  have he (e : Fin (k+2) → B.Index ⊕ Y.Index) :
      faceSign (marked e) h t r s • Series.eval (fun d => traced hc d L) (tuple φ B Y e) =
        ∑ S ∈ Finset.univ.erase Finset.univ, block φ B Y hc (Upper.mk L) S e := by
    by_cases hd : (marked e).Nonempty
    · simp only [tuple,block,dite_eq_left hd]
      rw [matching_trace,Finset.smul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [mul_smul,smul_comm]
    · simp [tuple,block,hd]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← (Taylor.splitTuple S).symm.sum_comp (block φ B Y hc (Upper.mk L) S),
    Fintype.sum_prod_type]

/-- **The upper faces of the contracted graphs are a linear function of the two components of the
vector field.** -/
theorem trace_classes (hd : 0 < h+r+(t+s)) :
    Series.eval (fun d => traced hc d L) (faces φ B Y P.bound) =
      properValue φ B Y hG hc (show 0 < Upper.mk L from hL) (G.eta hd hG P g).val (eta B Y hc) := by
  have hp : 0 < Upper.mk L := hL
  rw [trace_blocks,Taylor.proper_regroup (family φ B Y hG hc hp) P.bound (block φ B Y hc (Upper.mk L))
    (family_empty φ B Y hG hc hp) (cutValue_block φ B Y hG hc hp) (block_large φ B Y hc),properValue]
  exact Finset.sum_congr rfl fun i _ => row φ B Y hG hc hp i hd


end HTProof.Pairing.Defect.Oriented
end
