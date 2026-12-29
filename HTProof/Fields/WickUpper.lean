module

public import HTProof.Fields.IntrinsicWickAction
public import HTProof.Universal.UpperFaces

/-!
# The upper faces and the kinetic part of the anomaly

Layer D, for statement D8 of `SPEC.md`, section 7, in particular for D1. The anomaly of the pair of
couplings is a sum over graphs. It is split into the sum `wickUpper` of the terms in which the heat
kernel `K_L` stands on one edge, and the sum `wickKinetic` of the terms with the differential of the
test fields (`wickAnomaly_split`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Operator.PairingData Koszul
open scoped Classical

/-- The anomaly of a theory without a defect, as a sum over graphs. -/
theorem Operator.PairingData.wickDefect_eq {ι R σ J β : Type} [Ring R] [Algebra ℂ R]
    [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype β] {H T : ℕ} (G : PairingData ι H T)
    (φ : TestField G.odd H T σ J) (P : Parameters R) (g : G.SpaceAt P (H+T))
    (hG : G.fields.Compatible) (hd : 0 < H+T) (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) {m : ℕ}
    (hm : P.ideal ^ m = ⊥)
    (hp : ∀ i, (-1 : ℂ) ^ (JetWord.degree G.odd (X i) + v i) = (-1 : ℂ) ^ (H+T))
    (hc : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ) ^ v i • c i)
    (hx : G.present X c = g.val) {L : ℝ} (hL : 0 < L) :
    G.wickDefect φ P g hG hd L = IntegralSum.value (TestIntegral.insertion L)
      (G.weightedExpansion φ P.hbar X v c (masterOrder (H+T)) m) := by
  unfold wickDefect
  split_ifs with hT
  · rw [(G.scale Complex.I).quantumDefect_eq φ P g _ hd L hL X v c hp hc ht hx hm,
      (G.scale (-Complex.I)).quantumDefect_eq φ P g _ hd L hL X v c hp hc ht hx hm,
      ← G.master_combine φ X v c P.hbar hT, map_neg, map_add, map_smul, map_smul]
    rfl
  · rw [G.quantumDefect_eq φ P g _ hd L hL X v c hp hc ht hx hm,
      ← G.master_odd φ X v c P.hbar hT, map_neg]
    rfl

namespace Defect.Intrinsic

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)

/-- The part of the anomaly with the heat kernel `K_L` on one edge. -/
def wickUpper (b : ℕ) (L : ℝ) : Response σ R :=
  IntegralSum.value (TestIntegral.upperSum L) (G.weightedExpansion φ P.hbar B.word B.parity B.coeff
      (masterOrder (h+r+(t+s))) b) +
    IntegralSum.value (TestIntegral.upperSum L) ((theory G.odd A r).weightedExpansion
      (test G.odd A φ ψ) P.hbar Y.word Y.parity Y.coeff (masterOrder (h+t)) b) +
    Graph.Defect.Intrinsic.Series.eval (fun d => d.upperSum L)
      (expansion φ ψ B Y (masterOrientation h t r s) b)

/-- The part of the anomaly with the differential of the test fields. -/
def wickKinetic (b : ℕ) (L : ℝ) : Response σ R :=
  IntegralSum.value (TestIntegral.kinetic L) (G.weightedExpansion φ P.hbar B.word B.parity B.coeff
      (masterOrder (h+r+(t+s))) b) +
    IntegralSum.value (TestIntegral.kinetic L) ((theory G.odd A r).weightedExpansion
      (test G.odd A φ ψ) P.hbar Y.word Y.parity Y.coeff (masterOrder (h+t)) b) +
    Graph.Defect.Intrinsic.Series.eval (fun d => d.kineticSum L)
      (expansion φ ψ B Y (masterOrientation h t r s) b)

omit [LinearOrder σ] [Fintype σ] in
/-- The anomaly of a sum over the graphs with one kind of vertices is the sum of the terms with the
heat kernel on one edge minus the kinetic part. -/
theorem value_insertion_split {H T : ℕ} (hd : 0 < H+T) {L : ℝ} (hL : 0 < L)
    (x : IntegralSum H T (Response σ R)) : IntegralSum.value (TestIntegral.insertion L) x =
      IntegralSum.value (TestIntegral.upperSum L) x -
        IntegralSum.value (TestIntegral.kinetic L) x := by
  simp only [IntegralSum.value_eq, ← Finset.sum_sub_distrib, ← sub_smul]
  exact Finset.sum_congr rfl fun d _ => by rw [d.insertion_split hd hL]

omit [LinearOrder σ] [Fintype σ] in
/-- The anomaly of a sum over the graphs with both kinds of vertices is the sum of the terms with
the heat kernel on one edge minus the kinetic part. -/
theorem eval_anomaly_split (L : ℝ) (x : Mixed h t r s σ R) :
    Graph.Defect.Intrinsic.Series.anomaly x L =
      Graph.Defect.Intrinsic.Series.eval (fun d => d.upperSum L) x -
        Graph.Defect.Intrinsic.Series.eval (fun d => d.kineticSum L) x := by
  have he (f : Graph.Defect.Intrinsic.Diagram h t r s → ℂ) :
      Graph.Defect.Intrinsic.Series.eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [Graph.Defect.Intrinsic.Series.anomaly, he, ← Finset.sum_sub_distrib, ← sub_smul]
  rfl

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)

/-- **The two parts of the anomaly.** -/
theorem wickAnomaly_split {b : ℕ} (hb : P.ideal^b = ⊥) {L : ℝ} (hL : 0 < L) :
    wickAnomaly φ ψ B Y hG hA hd hc L = wickUpper φ ψ B Y b L - wickKinetic φ ψ B Y b L := by
  rw [wickAnomaly, G.wickDefect_eq φ P g hG _ B.word B.parity B.coeff hb B.degree_eq B.mem
      B.homogeneous B.presents hL,
    (theory G.odd A r).wickDefect_eq (test G.odd A φ ψ) P δ _ hd Y.word Y.parity Y.coeff hb
      Y.degree_eq Y.mem Y.homogeneous Y.presents hL,
    independent φ ψ B Y _ P.nil hb, value_insertion_split (by omega) hL,
    value_insertion_split hd hL, eval_anomaly_split, wickUpper, wickKinetic]
  abel

end Defect.Intrinsic
end HTProof.Pairing
end
