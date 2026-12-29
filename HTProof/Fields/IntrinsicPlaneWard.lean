module

public import HTProof.Fields.IntrinsicPlaneRow

/-!
# The anomaly at a zero of the vector field as a sum of two differences

Layer F, for statement D8 of `SPEC.md`, section 7. In a term of the anomaly the graph on a proper
subset of the vertices, the inner graph, is contracted to one vertex. The other vertices are the
outer vertices. Let both equations of the theory hold, with the signs `faceOrientation` of the
graphs: `η(g) = 0`, and `η(δ) + M = 0` with eta of the theory on the defect and the mixed part `M`
of the vector field, which is the sum over the tight graphs with bulk and defect vertices. By the
first equation the inner graphs with bulk vertices only cancel. For outer vertices which are not all
on the defect the inner graphs with vertices of both kinds insert `M`, which is `-η(δ)` by the
second equation. Then the anomaly is the sum of two differences (`after_mc_plane`).

* `innerResidual`: for outer vertices which are not all on the defect, the contribution of the inner
  graphs with vertices only on the defect minus the insertion of `η(δ)`.
* `planeSpectators - insertions`: for outer vertices which are all on the defect, the insertion of
  `M` into the sums over the graphs of the whole theory minus its insertion into the sums of the
  theory on the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 174000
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

/-- For the outer terms `x`: the contribution of the inner graphs with vertices only on the defect
minus the insertion of eta of the theory on the defect at the last vertex. -/
def innerDifference (x : Fin n → B.Index ⊕ Y.Index) (hn : 0 < n) : Response σ R :=
  planeRow φ ψ B Y hc L x - insertDefect φ ψ B Y hc L x ht hL hn
    ((theory G.odd A r).eta ht (compatible G.odd A hA r) P δ).val

/-- The sum of the differences `innerDifference` over all tuples `x` of outer terms which are not
all on the defect, with the factor `1/n!` for `n` terms. -/
def innerResidual : Response σ R :=
  ∑ i ∈ Finset.range (P.bound-3), (Nat.factorial (i+1) : ℂ)⁻¹ •
    ∑ x : Fin (i+1) → B.Index ⊕ Y.Index, if (marked x)ᶜ.Nonempty then
      innerDifference φ ψ B Y hc L ht hL hA x (Nat.succ_pos _) else 0

/-- The insertion of the mixed part of the vector field at the last vertex, summed over all tuples
`z` of outer terms which are all on the defect, with the factor `1/n!` for `n` terms. -/
def planeSpectators : Response σ R :=
  ∑ i ∈ Finset.range (P.bound-3), (Nat.factorial (i+1) : ℂ)⁻¹ •
    ∑ z : Fin (i+1) → Y.Index,
      insertDefect φ ψ B Y hc L (Sum.inr ∘ z) ht hL (Nat.succ_pos _)
        (mixedEta B Y (faceOrientation h t r s) hc)

variable (he : Equations B Y (faceOrientation h t r s) hG hA ht hc)
include he

/-- If both equations hold, the contributions of all proper subsets of vertices to the anomaly are
the sum of `innerResidual` and `planeSpectators`. -/
theorem rectangle_mc :
    rectangle φ ψ B Y hc L = innerResidual φ ψ B Y hc L ht hL hA +
      planeSpectators φ ψ B Y hc L ht hL := by
  rw [rectangle_rows,innerResidual,planeSpectators,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := all_defect_sum (fun x : Fin (i+1) → B.Index ⊕ Y.Index =>
    insertDefect φ ψ B Y hc L x ht hL (Nat.succ_pos _) (mixedEta B Y (faceOrientation h t r s) hc))
  rw [← smul_add,← hh,← Finset.sum_add_distrib]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [row_mc φ ψ B Y hc L ht hL x (Nat.succ_pos _) hG hA he]
  by_cases hx : (marked x)ᶜ.Nonempty
  · rw [ite_eq_left hx,ite_eq_left hx,ite_eq_left hx,add_zero,innerDifference,
      defect_row_eq φ ψ B Y hc L x hx]
  · simp [hx]

/-- **The anomaly at a zero of the vector field** is the sum of the difference `innerResidual` and
of the difference of `planeSpectators` and `insertions`. -/
theorem after_mc_plane
    (Z : Presentation (theory G.odd A r) P (h+t+1)
      (mixedVector B Y (faceOrientation h t r s) ht hc)) :
    anomaly φ ψ B Y (faceOrientation h t r s) hG hA ht hc L =
      innerResidual φ ψ B Y hc L ht hL hA +
        (planeSpectators φ ψ B Y hc L ht hL -
          insertions φ ψ B Y (faceOrientation h t r s) ht hc Z L) := by
  rw [after_mc_rectangle φ ψ B Y hc L hG hA ht hL Z he,
    rectangle_mc φ ψ B Y hc L ht hL hG hA he,add_sub_assoc]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
