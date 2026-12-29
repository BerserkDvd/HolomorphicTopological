module

public import HTProof.Fields.DefectSquareTaylor
public import HTProof.Fields.DefectCollisionDescent

/-!
# The derivative of the upper faces along the vector field

Layer F, for statement D1 of `SPEC.md` with a defect (section 7). The couplings are shifted by an
odd parameter `θ` times perturbations `z` in the bulk and `w` on the defect. The coefficient of `θ`
in the sum over the upper faces of all graphs with a vertex on the defect, with the sign `faceSign`,
is computed as for the action in `DefectOddSum.lean` (`surface_shift`). If `z` and `w` are the two
components of the vector field, the one on the defect with the sign `(-1)^(r+s)` of the codimension,
this coefficient is the sum `traced` over the upper faces of the contracted graphs, up to the sign
`(-1)^(d+1)` for the dimension `d` of the bulk (`trace_shift`).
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

open OddExtension
variable {z : G.SpaceAt P (h+r+(t+s)+1)}
  {w : (labels G.odd h t r).SpaceAt P (h+t+1)}
  (Z : Presentation G P (h+r+(t+s)+1) z)
  (W : Presentation (labels G.odd h t r) P (h+t+1) w)

/-- The coefficient of `θ` in the sum over the upper faces at the shifted couplings is the function
`properValue` at `z` and `(-1)^(r+s) w`, up to the sign `(-1)^(d+1)`. The perturbations `z` and `w`
have coefficients in the square of the ideal of the parameters. -/
theorem surface_shift
    (hz : ∀ i, Z.coeff i ∈ P.ideal^2) (hw : ∀ i, W.coeff i ∈ P.ideal^2) :
    (-1 : ℂ)^(h+r+(t+s)+1) • (coeff P.parity).lTensor _
      (Marked.graphSeries (Upper.mk L) (faces φ (shift B Z) (shift Y W) P.extend.bound)) =
    properValue φ B Y hG hc (show 0 < Upper.mk L from hL) z.val ((-1 : ℂ)^(r+s) • w.val) := by
  have hp : 0 < Upper.mk L := hL
  rw [surface_eval,map_sum,Finset.smul_sum]
  unfold properValue
  have hsub : P.bound-3 ≤ P.extend.bound-2 := by change _ ≤ P.bound+1-2; omega
  refine Eq.trans (Finset.sum_subset (Finset.range_mono hsub) ?_).symm ?_
  · intro k _ hk
    rw [Finset.mem_range] at hk
    rw [map_smul,map_sum,tail_zero φ B Y Z W hz hw k (by omega),smul_zero,smul_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,map_sum,odd_order φ B Y hG hc hp Z W]

/-- **The derivative of the upper faces along the vector field** is the sum over the upper faces of
the contracted graphs. The derivative is the coefficient of `θ`, times the sign `(-1)^(d+1)`. -/
theorem trace_shift (hd : 0 < h+r+(t+s))
    {Z : Presentation G P (h+r+(t+s)+1) (G.eta hd hG P g)}
    {W : Presentation (labels G.odd h t r) P (h+t+1) (direction B Y hc)}
    (hz : ∀ i, Z.coeff i ∈ P.ideal^2) (hw : ∀ i, W.coeff i ∈ P.ideal^2) (hl : 0 < L) :
    (-1 : ℂ)^(h+r+(t+s)+1) • (coeff P.parity).lTensor _
      (Marked.graphSeries (Upper.mk L) (faces φ (shift B Z) (shift Y W) P.extend.bound)) =
      Series.eval (fun d => traced hc d L) (faces φ B Y P.bound) := by
  have he : (-1 : ℂ)^(r+s) • (direction B Y hc).val = eta B Y hc := by
    change (-1 : ℂ)^(r+s) • ((-1 : ℂ)^(r+s) • eta B Y hc) = _
    rw [smul_smul,negOne_sq,one_smul]
  rw [trace_classes φ B Y hG hc hl hd,surface_shift φ B Y hG hc hl Z W hz hw]
  erw [he]


end HTProof.Pairing.Defect.Oriented
end
