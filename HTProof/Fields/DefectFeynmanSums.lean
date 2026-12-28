module

public import HTProof.Fields.FeynmanSums
public import HTProof.Fields.IntrinsicOrient
public import HTProof.Fields.WordFamilySums
public import HTProof.Universal.IntrinsicWickIntegral

/-!
# The regulated sums of a theory with a defect as sums of Feynman integrals

Layer D of `SPEC.md`, section 7, for the statements D8 and D12. The regulated sums and their
anomalies are defined by integrals over boxes of Schwinger times, with the signs `mixedOrder` and
`mixedMaster` of graphs with vertices in the bulk and on the defect. These are the sums in
`Defect.OffShell.limits`. Here they are written as sums over the connected matchings of the Feynman
integrals `Diagram.feynman` and `Diagram.feynmanAnomaly`: the integrals over the positions of the
propagators `P_ε^L` of the edges, in their order and with their holomorphic derivatives, times the
test form. In this form the signs `mixedOrder` and `mixedMaster` do not appear
(`Finite.regulated_sum`, `Finite.anomaly_sum`). The graphs with vertices of one kind are the ones of
`Wick.regulated_sum` and `Wick.defect_sum` in `FeynmanSums.lean`, for the theory in the bulk and for
the one on the defect.

As for bulk theories it is not proved that the second sum is `QW + ħΔW + ½{W,W}` for the functional
`W` given by the first sum.
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory
open scoped Classical

namespace Graph.Defect.Intrinsic.Diagram

variable {h t r s : ℕ}

/-- **The Feynman integral of a graph with vertices in the bulk and on the defect**: the integral
over the positions of the propagators `P_ε^L` of the edges times the test form. -/
def feynman (ε L : ℝ) (d : Diagram h t r s) : ℂ := ∫ w, positionProduct d.D d.a
  (fun e => edgeKernel d.D d.G d.E d.q (fun _ _ => slabPropagator ε L) e w) w

/-- The signed sum of the integrals with the heat kernel `K_L` on one edge and of the integral with
the differentiated test form. -/
def feynmanAnomaly (ε L : ℝ) (d : Diagram h t r s) : ℂ := (-1) ^ d.positionDegree *
  (∑ e, (-1) ^ (∑ j ∈ Finset.Iio e, (edgeDegree d.E h t r s j - 1)) *
      (∫ w, positionProduct d.D d.a (fun j => faceKernel d.D d.G d.E d.q ε L e j w) w) +
    (-1) ^ (∑ j, (edgeDegree d.E h t r s j - 1)) *
      ∫ w, positionProduct d.D (Form.d (posFrame _ _ _) d.a)
        (fun e => edgeKernel d.D d.G d.E d.q (fun _ _ => slabPropagator ε L) e w) w)

end Graph.Defect.Intrinsic.Diagram

namespace Pairing.Defect.Intrinsic.Finite

open Operator TensorProduct Koszul Operator.PairingData
open Graph.Defect.Intrinsic (Series Diagram)
open IntegralSum (value)

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ}
  [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (ℏ : R) (b : Family ι (h+r) R) (y : Family (Label ι κ r) h R)

/-- The orientation multiplies the coefficient of each graph. -/
theorem mixedSum_orient (χ : Orientation) (N : ℕ) :
    orient χ (mixedSum φ ψ ℏ b y (fun _ _ _ => 1) N) = mixedSum φ ψ ℏ b y χ N := by
  have hq {n : ℕ} (e : Fin (n+1) → b.Index ⊕ y.Index) :
      orient χ (mixedTuple φ ψ ℏ b y (fun _ _ _ => 1) e) = mixedTuple φ ψ ℏ b y χ e := by
    unfold mixedTuple
    split
    · simp only [map_sum, orient_term]
    · exact map_zero _
  simp only [mixedSum, mixedOrder, map_sum, map_smul, hq]

/-- The sum of the Feynman integrals `I` of the graphs with vertices of one kind and `I'` of the
graphs with vertices of both kinds, over the connected matchings with fewer than `N` vertices. -/
def feynmanSum (I : ∀ {H T : ℕ}, TestIntegral H T → ℂ) (I' : Diagram h t r s → ℂ) (N : ℕ) :
    Response σ R :=
  value I (G.expansion φ ℏ b.word b.parity b.coeff N) +
    value I ((theory G.odd A r).expansion (test G.odd A φ ψ) ℏ y.word y.parity y.coeff N) +
      Series.eval I' (mixedSum φ ψ ℏ b y (fun _ _ _ => 1) N)

/-- **The regulated action of a theory with a defect** is the sum over the connected matchings of
the Feynman integrals, with the propagators `P_ε^L` in front of the remaining fields. -/
theorem regulated_sum {ε : ℝ} (hε : 0 < ε) (L : ℝ) (N : ℕ) : regulated φ ψ ℏ b y N ε L =
    feynmanSum φ ψ ℏ b y (Wick.feynman ε L) (Diagram.feynman ε L) N := by
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Wick.regulated_sum G φ ℏ b.word b.parity b.coeff N hε L)
    (Wick.regulated_sum (theory G.odd A r) (test G.odd A φ ψ) ℏ y.word y.parity y.coeff N hε L)) ?_
  rw [← mixedSum_orient, Series.atCutoff, eval_orient]
  refine congrArg (Series.eval · _) (funext fun d => ?_)
  exact d.mixedOrder_integral hε

/-- **The anomaly of the regulated action** is the sum over the connected matchings of the integrals
with the heat kernel on one edge and of those with the differentiated fields. -/
theorem anomaly_sum (hd : 0 < h+t) {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (N : ℕ) :
    regulatedAnomaly φ ψ ℏ b y N ε L =
      feynmanSum φ ψ ℏ b y (Wick.feynmanDefect ε L) (Diagram.feynmanAnomaly ε L) N := by
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Wick.defect_sum G φ ℏ b.word b.parity b.coeff N
    (by omega) hε hL) (Wick.defect_sum (theory G.odd A r) (test G.odd A φ ψ) ℏ y.word y.parity
      y.coeff N hd hε hL)) ?_
  rw [← mixedSum_orient, Series.anomalyAt, eval_orient]
  refine congrArg (Series.eval · _) (funext fun d => ?_)
  exact d.mixedMaster_integral hε hL

end Pairing.Defect.Intrinsic.Finite

end HTProof
end
