module

public import HTProof.Uniform.DefectBlocks
public import HTProof.Uniform.DefectSquare
public import HTProof.Uniform.GenusAction

/-!
# The effective action of a pair of uniform couplings

Layer D, for statements M3 and M6 of `SPEC.md`, section 8. Let `g` be a uniform coupling of the bulk, `δ` one on the
defect, and `φ` and `ψ` test fields of the bulk and of the defect with values in matrices. The effective action
`defectAction g δ φ ψ L` and the left side `defectAnomaly g δ φ ψ L` of the master equation are finitely supported
functions of the number `b` of traces, with coefficients in the polynomials in `ħ²` and the `ν_a`. They contain the
graphs of the bulk, the graphs of the theory on the defect and the graphs with vertices of both kinds.

* `defectAction_eq`, `defectAnomaly_eq`: the sums over the graphs for every presentation of `g` and `δ` by words.
* `defectAction_ev`, `defectAnomaly_ev`: the values for all finite sets of indices and all even `ħ`. By
  `defectRegulated_ev` this holds also with a cutoff.
* Statements D2 to D4 for each number of traces are in `DefectMaster.lean`: `tendsto_defectAction`,
  `tendsto_defectAnomaly`, `defectAction_small`, `defectAnomaly_variation`, `defectEta_eq_zero_iff`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect.Intrinsic Graph TensorProduct Filter Topology
open Graph.Defect.Intrinsic (Diagram Series)
open Strings.Lines (Typed sizes)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι κ C I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ} {q : Types ι C} {q' : Types κ C}
  {R : Type} [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}

/-! ## Families of words -/

section Family

variable {τ : I → C} [Fintype I] (f : TraceFamily q (h+r) (Coeff C R))
  (f' : TraceFamily (defectTypes q q' r) h (Coeff C R))
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J) (N : ℕ)

/-- The regulated sum over the graphs, with the times of the edges in `[ε, L]`, by the number of traces. -/
def TraceFamily.defectRegulated (ε L : ℝ) : ℕ →₀ Response σ (Coeff C R) :=
  f.defectSum φ ψ f' (TestIntegral.regulated ε L) (fun d => Graph.Defect.regulated d.density L ε) wickOrder
    (wickOrientation h t r s) N

/-- The regulated left side of the master equation, by the number of traces. -/
def TraceFamily.defectRegulatedAnomaly (ε L : ℝ) : ℕ →₀ Response σ (Coeff C R) :=
  f.defectSum φ ψ f' (TestIntegral.defect ε L) (fun d => d.anomalyAt ε L) masterOrder (masterOrientation h t r s) N

/-- The sum over the graphs without the cutoff, by the number of traces. -/
def TraceFamily.defectAction (L : ℝ) : ℕ →₀ Response σ (Coeff C R) :=
  f.defectSum φ ψ f' (TestIntegral.effective L) (fun d => Graph.Defect.value d.density L) wickOrder
    (wickOrientation h t r s) N

/-- The left side of the master equation without the cutoff, by the number of traces. -/
def TraceFamily.defectAnomaly (L : ℝ) : ℕ →₀ Response σ (Coeff C R) :=
  f.defectSum φ ψ f' (TestIntegral.insertion L) (fun d => d.anomaly L) masterOrder (masterOrientation h t r s) N

variable {f f'} (hq : Opposite q G) (hq' : Opposite q' A)
include hq hq'

/-- **M3 with a cutoff, for a theory with a defect.** The regulated sum for the words in the entries of the matrices
is the sum over the number `b` of traces of `ħ^(b-1)` times the values of the coefficients. -/
theorem defectRegulated_ev (P : Parameters R) (ε L : ℝ) :
    Finite.regulated φ ψ P.hbar (f.expand (Names.self G) P) (f'.expand (Names.defect G A) P) N ε L =
      boundaryTotal P (sizes τ) (f.defectRegulated f' φ ψ N ε L) :=
  (TraceFamily.defectSum_value φ ψ hq hq' P _ _ _ _ N).symm

/-- The values of the regulated left side of the master equation. -/
theorem defectRegulatedAnomaly_ev (P : Parameters R) (ε L : ℝ) :
    Finite.regulatedAnomaly φ ψ P.hbar (f.expand (Names.self G) P) (f'.expand (Names.defect G A) P) N ε L =
      boundaryTotal P (sizes τ) (f.defectRegulatedAnomaly f' φ ψ N ε L) :=
  (TraceFamily.defectSum_value φ ψ hq hq' P _ _ _ _ N).symm

variable {N} (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s)))
  (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t)) (hN : f.vertexBound P ≤ N) {L : ℝ}
    (hL : 0 < L)
  (g : (G.matrices q τ).SpaceAt P (h+r+(t+s))) (hg : g.val = value (G.matrices q τ) (Names.self G) P (f.sum G.odd))
  (δ : FiniteCoupling (G.matrices q τ) (A.matrices q' τ) P) (hδ : δ.val =
    value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P (f'.sum (theory G.odd A r).odd))
include hG hA hd hc hf hf' hN hL hg hδ

/-- The values of the sums over the graphs for presentations by words. -/
theorem TraceFamily.Good.defectAction_value :
    boundaryTotal P (sizes τ) (f.defectAction f' φ ψ N L) = FiniteCoupling.action φ ψ g δ L := by
  have h1 := (hf.expand (G.matrices q τ) (Names.self G)).1
  refine (TraceFamily.defectSum_value φ ψ hq hq' P _ _ _ _ N).trans ?_
  exact (FiniteCoupling.action_eq (matrices_compatible q τ hG) (matrices_compatible q' τ hA) hd hc φ ψ
    (Family.presentation h1 (hf.small_expand τ) (g := g) ((f.value_sum _ _ P).symm.trans hg.symm))
      (hδ ▸ hf'.presents τ) ((f.vertexBound_expand τ (Names.self G)).trans hN) hL).symm

theorem TraceFamily.Good.defectAnomaly_value :
    boundaryTotal P (sizes τ) (f.defectAnomaly f' φ ψ N L) = FiniteCoupling.anomaly φ ψ g δ L := by
  have h1 := (hf.expand (G.matrices q τ) (Names.self G)).1
  refine (TraceFamily.defectSum_value φ ψ hq hq' P _ _ _ _ N).trans ?_
  exact (FiniteCoupling.anomaly_eq (matrices_compatible q τ hG) (matrices_compatible q' τ hA) hd hc φ ψ
    (Family.presentation h1 (hf.small_expand τ) (g := g) ((f.value_sum _ _ P).symm.trans hg.symm))
      (hδ ▸ hf'.presents τ) ((f.vertexBound_expand τ (Names.self G)).trans hN) hL).symm

end Family

/-! ## Block matrices -/

section Blocks

variable {τ : I → C} [Fintype I] {K : Type} [Fintype K] (χ₀ : K → C) (n : ℕ) (f : TraceFamily q (h+r) (Coeff C R))
  (f' : TraceFamily (defectTypes q q' r) h (Coeff C R)) (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J)
  (ψ : TestField (A.matrices q' τ).odd h t σ J) (N : ℕ) (hd : 0 < h+t) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)
include hd hc hL

/-- On the test fields `φ ⊗ 1_n` and `ψ ⊗ 1_n` the part of the action with `b` traces gets the factor `n^b`. -/
theorem TraceFamily.defectAction_block : f.defectAction f' (blockField χ₀ n φ) (blockField χ₀ n ψ) N L =
    scaleWords n (f.defectAction f' φ ψ N L) :=
  TraceFamily.defectSum_block φ ψ f f' (TestIntegral.effective_linear (Defect.dim_pos hc) hL)
    (TestIntegral.effective_linear hd hL) (effective_zeroAtZero L) _ _ N

/-- The same factor for the left side of the master equation. -/
theorem TraceFamily.defectAnomaly_block : f.defectAnomaly f' (blockField χ₀ n φ) (blockField χ₀ n ψ) N L =
    scaleWords n (f.defectAnomaly f' φ ψ N L) :=
  TraceFamily.defectSum_block φ ψ f f' (TestIntegral.insertion_linear (Defect.dim_pos hc) hL)
    (TestIntegral.insertion_linear hd hL) (anomaly_zeroAtZero L) _ _ N

end Blocks

/-! ## The effective action -/

section Action

variable {τ : I → C} [Fintype I] (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P)
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)

/-- **The effective action** `W_b^L(g, δ)(φ, ψ)` of a theory with a defect, as a function of the number `b` of traces.
It is the sum over the graphs for every presentation of `g` and `δ` by words (`defectAction_eq`). -/
def defectAction (L : ℝ) : ℕ →₀ Response σ (Coeff C R) :=
  g.exists_family.choose.defectAction δ.exists_family.choose φ ψ (g.exists_family.choose.vertexBound P) L

/-- **The left side of the master equation** of a theory with a defect, as a function of the number `b` of traces. -/
def defectAnomaly (L : ℝ) : ℕ →₀ Response σ (Coeff C R) :=
  g.exists_family.choose.defectAnomaly δ.exists_family.choose φ ψ (g.exists_family.choose.vertexBound P) L

variable (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A) {L : ℝ} (hL : 0 < L)
include hd hc hG hA hq hq' hL

/-- **M3 for pairs: the sum over the graphs.** Every presentation of `g` and `δ` by words gives the effective action. -/
theorem defectAction_eq {f : TraceFamily q (h+r) (Coeff C R)} (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s)))
    (hg : f.sum G.odd = g.val) {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
    (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N) :
    defectAction g δ φ ψ L = f.defectAction f' φ ψ N L := by
  obtain ⟨h1, h2⟩ := g.exists_family.choose_spec
  obtain ⟨h3, h4⟩ := δ.exists_family.choose_spec
  refine sub_eq_zero.mp (eq_zero_of_blockTypes P τ _ fun n K _ χ₀ ħ _ => ?_)
  rw [map_sub, defectAction, ← TraceFamily.defectAction_block χ₀ n _ _ φ ψ _ hd hc hL,
    ← TraceFamily.defectAction_block χ₀ n _ _ φ ψ _ hd hc hL, map_sub, sub_eq_zero]
  let ev₁ := g.ev (blockTypes τ χ₀ n) (algebraMap ℂ R ħ) (P.parity.commutes ħ)
  let ev₂ := δ.ev (blockTypes τ χ₀ n) (algebraMap ℂ R ħ) (P.parity.commutes ħ)
  exact (TraceFamily.Good.defectAction_value (P := P.atNumber ħ) (blockField χ₀ n φ) (blockField χ₀ n ψ) hq hq' hG hA
    hd hc
    h1 h3 le_rfl hL ev₁ (congrArg _ h2.symm) ev₂ (congrArg _ h4.symm)).trans
      (TraceFamily.Good.defectAction_value (P := P.atNumber ħ) (blockField χ₀ n φ) (blockField χ₀ n ψ) hq hq' hG hA hd
        hc
        hf hf' hN hL ev₁ (congrArg _ hg.symm) ev₂ (congrArg _ hδ.symm)).symm

/-- **M3 for pairs: the sum over the graphs for the anomaly.** -/
theorem defectAnomaly_eq {f : TraceFamily q (h+r) (Coeff C R)} (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s)))
    (hg : f.sum G.odd = g.val) {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
    (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N) :
    defectAnomaly g δ φ ψ L = f.defectAnomaly f' φ ψ N L := by
  obtain ⟨h1, h2⟩ := g.exists_family.choose_spec
  obtain ⟨h3, h4⟩ := δ.exists_family.choose_spec
  refine sub_eq_zero.mp (eq_zero_of_blockTypes P τ _ fun n K _ χ₀ ħ _ => ?_)
  rw [map_sub, defectAnomaly, ← TraceFamily.defectAnomaly_block χ₀ n _ _ φ ψ _ hd hc hL,
    ← TraceFamily.defectAnomaly_block χ₀ n _ _ φ ψ _ hd hc hL, map_sub, sub_eq_zero]
  let ev₁ := g.ev (blockTypes τ χ₀ n) (algebraMap ℂ R ħ) (P.parity.commutes ħ)
  let ev₂ := δ.ev (blockTypes τ χ₀ n) (algebraMap ℂ R ħ) (P.parity.commutes ħ)
  exact (TraceFamily.Good.defectAnomaly_value (P := P.atNumber ħ) (blockField χ₀ n φ) (blockField χ₀ n ψ) hq hq' hG hA
    hd hc
    h1 h3 le_rfl hL ev₁ (congrArg _ h2.symm) ev₂ (congrArg _ h4.symm)).trans
      (TraceFamily.Good.defectAnomaly_value (P := P.atNumber ħ) (blockField χ₀ n φ) (blockField χ₀ n ψ) hq hq' hG hA
        hd hc
        hf hf' hN hL ev₁ (congrArg _ hg.symm) ev₂ (congrArg _ hδ.symm)).symm

/-- **M3 for pairs: the values.** For every even `ħ` the effective action of the theory of the matrix entries with its
defect is the sum over the number `b` of traces of `ħ^(b-1)` times the value of `W_b^L(g, δ)(φ, ψ)` at `ħ²` and
`ν_a = ħ N_a`. -/
theorem defectAction_ev (ħ : R) (he : P.parity ħ = ħ) :
    FiniteCoupling.action φ ψ (g.ev τ ħ he) (δ.ev τ ħ he) L =
      boundaryTotal (P.atLoop ħ he) (sizes τ) (defectAction g δ φ ψ L) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  obtain ⟨f', hf', hδ⟩ := δ.exists_family
  rw [defectAction_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ le_rfl]
  exact (TraceFamily.Good.defectAction_value (P := P.atLoop ħ he) φ ψ hq hq' hG hA hd hc hf hf' le_rfl hL _
    (congrArg _ hg.symm) _ (congrArg _ hδ.symm)).symm

/-- The values of the left side of the master equation. -/
theorem defectAnomaly_ev (ħ : R) (he : P.parity ħ = ħ) :
    FiniteCoupling.anomaly φ ψ (g.ev τ ħ he) (δ.ev τ ħ he) L =
      boundaryTotal (P.atLoop ħ he) (sizes τ) (defectAnomaly g δ φ ψ L) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  obtain ⟨f', hf', hδ⟩ := δ.exists_family
  rw [defectAnomaly_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ le_rfl]
  exact (TraceFamily.Good.defectAnomaly_value (P := P.atLoop ħ he) φ ψ hq hq' hG hA hd hc hf hf' le_rfl hL _
    (congrArg _ hg.symm) _ (congrArg _ hδ.symm)).symm

end Action

end HTProof.Uniform
end
