module

public import HTProof.Fields.IntrinsicPlaneContract
public import HTProof.Fields.IntrinsicPlaneWard

/-!
# The graphs with outer vertices in the bulk cancel at a zero of the vector field

Layer F, for statement D8 of `SPEC.md`, section 7. In a term of the anomaly the graph on a proper
subset of the vertices, the inner graph, is contracted to one vertex. The other vertices are the
outer vertices. The sum over the inner graphs with all vertices on the defect is the insertion of
`η(δ)`, eta of the theory on the defect, at the new vertex (`plane_row_eq`). So the difference
`innerResidual` is zero.

If both equations of the theory hold, with the signs `faceOrientation` of the graphs, the anomaly is
therefore the difference of `planeSpectators` and `insertions` (`after_mc_spectators`). In both sums
all outer vertices are on the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 164000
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

variable (hA : A.fields.Compatible)

/-- **The inner graphs with all vertices on the defect** insert eta of the theory on the defect at
the last vertex, for any outer terms `x`. -/
theorem plane_row_eq :
    planeRow φ ψ B Y hc L x =
      insertDefect φ ψ B Y hc L x ht hL hn
        ((theory G.odd A r).eta ht (compatible G.odd A hA r) P δ).val := by
  rw [(theory G.odd A r).eta_eq _ _ P δ Y.word Y.parity Y.coeff P.nil
    Y.degree_eq Y.mem Y.homogeneous Y.presents,PairingData.finiteEta,planeRow,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PairingData.etaOrder,map_smul,map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun z _ => ?_)
  have hp : Profile (degree (theory G.odd A r).odd ∘ (Y.word ∘ z)) (Y.parity ∘ z)
      (width Finset.univ h t r s) := by
    intro i
    simpa [width] using Y.degree_eq (z i)
  exact (plane_contract G A (ambientTest G A φ ψ) P.hbar L _ _ ht hc hL hn
    ⟨Fin.last _,by simp⟩ _ _ (Y.word ∘ z) (Y.parity ∘ z) (Y.coeff ∘ z) hp).symm

/-- The difference `innerResidual` is zero. -/
theorem innerResidual_zero :
    innerResidual φ ψ B Y hc L ht hL hA = 0 := by
  simp [innerResidual,innerDifference,plane_row_eq φ ψ B Y hc L ht hL _ _ hA]

/-- If both equations hold, the contributions of all proper subsets of vertices to the anomaly are
the insertions of the mixed part of the vector field into graphs whose outer vertices are all on the
defect. -/
theorem selected_plane (hG : G.fields.Compatible)
    (he : Equations B Y (faceOrientation h t r s) hG hA ht hc) :
    selectedSum φ ψ B Y hc L = planeSpectators φ ψ B Y hc L ht hL := by
  rw [selected_rectangle φ ψ B Y hc L hG hA ht hL,
    rectangle_mc φ ψ B Y hc L ht hL hG hA he,innerResidual_zero,zero_add]

/-- **The anomaly at a zero of the vector field** is the difference of `planeSpectators` and
`insertions`. -/
theorem after_mc_spectators (hG : G.fields.Compatible)
    (Z : Presentation (theory G.odd A r) P (h+t+1)
      (mixedVector B Y (faceOrientation h t r s) ht hc))
    (he : Equations B Y (faceOrientation h t r s) hG hA ht hc) :
    anomaly φ ψ B Y (faceOrientation h t r s) hG hA ht hc L =
      planeSpectators φ ψ B Y hc L ht hL -
        insertions φ ψ B Y (faceOrientation h t r s) ht hc Z L := by
  rw [after_mc_plane φ ψ B Y hc L ht hL hG hA he Z,innerResidual_zero,zero_add]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
