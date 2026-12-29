module

public import HTProof.Fields.WickUpper
public import HTProof.Fields.WordFamily
public import HTProof.Fields.IntrinsicBaseChange

/-!
# The sums over graphs for families of words

Layer F, for statement D12 of `SPEC.md`. The sums over graphs of statement D8 are defined here for a
family `b` of words of the bulk theory and a family `y` of words on the defect, with any
coefficients, over the graphs with fewer than `N` vertices: the regulated sum (`regulated`), its
anomaly (`regulatedAnomaly`), the two sums without the cut-off `ε` (`action`, `anomaly`), and the
vector field on the coupling of the defect (`eta`). For presentations of small couplings they are
the sums of statement D8, for every `N` which is at least the bound of the parameters
(`regulated_presentation`, `action_presentation`, `anomaly_presentation`, `eta_presentation`).

All sums are finite linear combinations of convergent integrals of graphs. So the regulated sums and
their anomalies converge without counterterms. At small scales only the graphs without edges
contribute, and the action tends to the sum of the integrals of the two families.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul Operator.PairingData Filter Topology
open Graph.Defect.Intrinsic (Series)
open IntegralSum (value)
open scoped Classical

/-- At scale zero only the graphs without edges contribute to the connected expansion. -/
theorem Operator.PairingData.weightedExpansion_bare {ν σ J R β : Type} [LinearOrder σ] [Fintype σ]
    [Fintype J] [Fintype β] [Ring R] [Algebra ℂ R] {H T : ℕ} (F : PairingData ν H T)
    (φ : TestField F.odd H T σ J) (ℏ : R) (X : β → JetWord ν H) (v : β → ℕ) (c : β → R)
    (w : ℕ → ℂ) (N : ℕ) : value TestIntegral.bare (F.weightedExpansion φ ℏ X v c w N) =
      w 0 • (F.integratedClass φ).rTensor R (F.present X c) := by
  simp only [weightedExpansion, map_add, map_sum, map_smul, connectedTerm_bare, smul_zero,
    Finset.sum_const_zero, add_zero, TestField.vertexTerm_bare, interaction_present, interaction]

namespace Defect.Intrinsic.Finite

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s n : ℕ}
  [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (ℏ : R) (b : Family ι (h+r) R) (y : Family (Label ι κ r) h R) (χ : Orientation)

section Definitions

/-- The sum over the matchings for a tuple of words, if it has words of both kinds. -/
def mixedTuple (e : Fin (n+1) → b.Index ⊕ y.Index) : Mixed h t r s σ R :=
  if hd : (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty then
    ∑ p, term (marked e) hd.1 hd.2 G A (ambientTest G A φ ψ) χ ℏ
      (Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word) ∘ e)
      (Sum.elim b.parity y.parity ∘ e) (Sum.elim b.coeff y.coeff ∘ e) p
  else 0

/-- The sum over the graphs with `k+2` vertices of both kinds. -/
def mixedOrder (k : ℕ) : Mixed h t r s σ R :=
  (Nat.factorial (k+2) : ℂ)⁻¹ • ∑ e : Fin (k+2) → b.Index ⊕ y.Index, mixedTuple φ ψ ℏ b y χ e

/-- **The sum over the graphs with vertices of both kinds** and fewer than `N` vertices. -/
def mixedSum (N : ℕ) : Mixed h t r s σ R := ∑ k ∈ Finset.range (N-2), mixedOrder φ ψ ℏ b y χ k

/-- The sum over the graphs with vertices of one kind: the graphs of the bulk theory and those of
the theory on the defect. The function `I` gives the value of a graph, and `w d m` is the sign of a
graph with `m` edges in the dimension `d`. -/
def pureSum (I : ∀ {H T : ℕ}, TestIntegral H T → ℂ) (w : ℕ → ℕ → ℂ) (N : ℕ) : Response σ R :=
  value I (G.weightedExpansion φ ℏ b.word b.parity b.coeff (w (h+r+(t+s))) N) +
    value I ((theory G.odd A r).weightedExpansion (test G.odd A φ ψ) ℏ y.word y.parity y.coeff
      (w (h+t)) N)

/-- **The regulated sum over connected graphs** with fewer than `N` vertices, with the signs of
Wick's theorem. -/
def regulated (N : ℕ) (ε L : ℝ) : Response σ R :=
  pureSum φ ψ ℏ b y (TestIntegral.regulated ε L) wickOrder N +
    (mixedSum φ ψ ℏ b y (wickOrientation h t r s) N).atCutoff ε L

/-- The anomaly of the regulated sum. -/
def regulatedAnomaly (N : ℕ) (ε L : ℝ) : Response σ R :=
  pureSum φ ψ ℏ b y (TestIntegral.defect ε L) masterOrder N +
    (mixedSum φ ψ ℏ b y (masterOrientation h t r s) N).anomalyAt ε L

/-- **The sum over connected graphs** without the cut-off `ε`. -/
def action (N : ℕ) (L : ℝ) : Response σ R :=
  pureSum φ ψ ℏ b y (TestIntegral.effective L) wickOrder N +
    (mixedSum φ ψ ℏ b y (wickOrientation h t r s) N).effective L

/-- The anomaly without the cut-off `ε`. -/
def anomaly (N : ℕ) (L : ℝ) : Response σ R :=
  pureSum φ ψ ℏ b y (TestIntegral.insertion L) masterOrder N +
    (mixedSum φ ψ ℏ b y (masterOrientation h t r s) N).anomaly L

/-- The contribution of a tuple of words to the vector field. -/
def etaTuple (hc : 0 < r+s) (e : Fin (n+1) → b.Index ⊕ y.Index) : Local G.odd A r ⊗[ℂ] R :=
  if hd : (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty then
    ∑ p, etaTerm (marked e) hd.1 hd.2 hc G A χ ℏ
      (Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word) ∘ e)
      (Sum.elim b.parity y.parity ∘ e) (Sum.elim b.coeff y.coeff ∘ e) p
  else 0

/-- **The vector field on the coupling of the defect**, for families of words. Let `p = h+t`. It is
the eta function of the theory on the defect, with the loop parameter multiplied by `loopSign p`,
plus `(-1)^p` times the sum over the tight graphs with both kinds of vertices. The graphs have fewer
than `N` vertices. -/
def eta (hd : 0 < h+t) (hc : 0 < r+s) (N : ℕ) : Local G.odd A r ⊗[ℂ] R :=
  (theory G.odd A r).finiteEta hd (loopSign (h+t) • ℏ) y.word y.parity y.coeff N +
    (-1 : ℂ)^(h+t) • ∑ k ∈ Finset.range (N-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
      ∑ e : Fin (k+2) → b.Index ⊕ y.Index,
        etaTuple (G := G) (A := A) ℏ b y (masterOrientation h t r s) hc e

end Definitions

section Presentations

variable {P : Parameters R} {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)

/-- **For presentations of small couplings** these are the regulated sums of statement D8. -/
theorem regulated_presentation (N : ℕ) (ε L : ℝ) :
    regulated φ ψ P.hbar (.ofPresentation B) (.ofPresentation Y) N ε L =
      wickRegulated φ ψ B Y N ε L := rfl

theorem regulatedAnomaly_presentation (N : ℕ) (ε L : ℝ) :
    regulatedAnomaly φ ψ P.hbar (.ofPresentation B) (.ofPresentation Y) N ε L =
      wickRegulatedAnomaly φ ψ B Y N ε L := rfl

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  {N : ℕ} (hN : P.bound ≤ N) {L : ℝ} (hL : 0 < L)

include hN hL in
/-- **The action of statement D8 as a sum over graphs.** -/
theorem action_presentation :
    action φ ψ P.hbar (.ofPresentation B) (.ofPresentation Y) N L =
      wickAction φ ψ B Y hG hA hd hc L := by
  have hb := P.nil_of_le hN
  rw [wickAction, G.wickAction_eq φ P g hG _ B.word B.parity B.coeff hb B.degree_eq B.mem
      B.homogeneous B.presents hL,
    (theory G.odd A r).wickAction_eq (test G.odd A φ ψ) P δ _ hd Y.word Y.parity Y.coeff hb
      Y.degree_eq Y.mem Y.homogeneous Y.presents hL, independent φ ψ B Y _ P.nil hb]
  rfl

include hN hL in
/-- **The anomaly of statement D8 as a sum over graphs.** -/
theorem anomaly_presentation :
    anomaly φ ψ P.hbar (.ofPresentation B) (.ofPresentation Y) N L =
      wickAnomaly φ ψ B Y hG hA hd hc L := by
  have hb := P.nil_of_le hN
  rw [wickAnomaly, G.wickDefect_eq φ P g hG _ B.word B.parity B.coeff hb B.degree_eq B.mem
      B.homogeneous B.presents hL,
    (theory G.odd A r).wickDefect_eq (test G.odd A φ ψ) P δ _ hd Y.word Y.parity Y.coeff hb
      Y.degree_eq Y.mem Y.homogeneous Y.presents hL, independent φ ψ B Y _ P.nil hb]
  rfl

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
include hN in
/-- **The vector field of statement D8 as a sum over graphs.** -/
theorem eta_presentation :
    eta (G := G) (A := A) P.hbar (.ofPresentation B) (.ofPresentation Y) hd hc N =
      (defectEtaOf B Y hA hd hc).val := by
  change _ = ((theory G.odd A r).eta hd _ (P.withLoop (loopSign (h+t))) δ).val +
    (-1 : ℂ)^(h+t) • mixedEta B Y _ hc
  rw [(theory G.odd A r).eta_eq hd _ (P.withLoop (loopSign (h+t))) δ Y.word Y.parity Y.coeff
    (P.nil_of_le hN) Y.degree_eq Y.mem Y.homogeneous Y.presents, mixed_bound B Y _ hc hN]
  rfl

end Presentations

section Limits

/-- At scale zero the sum over the graphs with vertices of one kind is the sum of the integrals of
the two families. -/
theorem pureSum_bare (N : ℕ) : pureSum φ ψ ℏ b y TestIntegral.bare wickOrder N =
    (G.integratedClass φ).rTensor R (b.value G) +
      (integral G.odd A φ ψ).rTensor R (y.value (theory G.odd A r)) := by
  simp only [pureSum, weightedExpansion_bare, wickOrder_zero, one_smul]
  rfl

variable {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℂ W] (p : Response σ R →ₗ[ℂ] W) (N : ℕ) (hd : 0 < h+t) (hc : 0 < r+s)

include hd hc

/-- **The regulated sums converge without counterterms.** -/
theorem tendsto_regulated {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (regulated φ ψ ℏ b y N ε L)) (𝓝[>] 0) (𝓝 (p (action φ ψ ℏ b y N L))) := by
  simp only [regulated, action, pureSum, map_add]
  exact ((IntegralSum.cutoff _ p (dim_pos hc) hL).add (IntegralSum.cutoff _ p hd hL)).add
    (Series.limit _ p hc hL)

/-- The anomalies of the regulated sums converge. -/
theorem tendsto_regulatedAnomaly {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (regulatedAnomaly φ ψ ℏ b y N ε L)) (𝓝[>] 0)
      (𝓝 (p (anomaly φ ψ ℏ b y N L))) := by
  simp only [regulatedAnomaly, anomaly, pureSum, map_add]
  exact ((IntegralSum.ward _ p (dim_pos hc) hL).add (IntegralSum.ward _ p hd hL)).add
    (Series.anomaly_limit _ p hc hL)

/-- At small scales the action tends to the sum of the integrals of the two families. -/
theorem action_small :
    Tendsto (fun L => p (action φ ψ ℏ b y N L)) (𝓝[>] 0)
      (𝓝 (p ((G.integratedClass φ).rTensor R (b.value G) +
        (integral G.odd A φ ψ).rTensor R (y.value (theory G.odd A r))))) := by
  rw [← pureSum_bare φ ψ ℏ b y N, ← add_zero (p _)]
  simp only [action, pureSum, map_add]
  exact ((IntegralSum.small _ p (dim_pos hc)).add (IntegralSum.small _ p hd)).add
    (Series.small _ p hc)

end Limits

end Defect.Intrinsic.Finite
end HTProof.Pairing
end
