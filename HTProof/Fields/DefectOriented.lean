module

public import HTProof.Fields.DefectPhase

/-!
# Coupled expansion with the signs of the volume and of the faces

Section 7, for the proof of D8 for a defect without fields of its own. These are auxiliary sums over
graphs with the signs `volumeSign` and `faceSign`, for which the cuts of the graphs match. They are
not the sums of D8, which have the signs of Wick's theorem. `OrientedWickExistence.lean` writes
those as combinations of the sums here. If the dimension of the bulk is odd or that of the defect
even, both signs are one (`ordinary_signs`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open Operator Filter Topology Graph TensorProduct
open scoped Classical
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s)

abbrev Weight := ∀ {n : ℕ}, Finset (Fin n) → ℂ

def weighted (f : Weight) (b : ℕ) : Mixed h t r s σ R :=
  ∑ k ∈ Finset.range (b-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, f (marked e) • tuple φ B Y e

theorem weighted_stable (f : Weight) {b b' : ℕ} (hb : P.ideal^b = ⊥) (hm : b ≤ b') :
    weighted φ B Y f b = weighted φ B Y f b' := by
  have hh (i : B.Index ⊕ Y.Index) : Sum.elim B.coeff Y.coeff i ∈ P.ideal := by
    cases i with
    | inl i => exact B.mem i
    | inr i => exact Y.mem i
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hm 2)) ?_
  intro k _ hn
  rw [Finset.mem_range] at hn
  rw [Finset.sum_eq_zero,smul_zero]
  intro e _
  unfold tuple
  split
  · rw [Finset.sum_eq_zero,smul_zero]
    exact fun p _ => term_cutoff _ _ _ _ _ _ _ _ hb (fun i => hh (e i)) (by omega) p
  · exact smul_zero _

theorem independent (f : Weight) {b b' : ℕ} (hb : P.ideal^b = ⊥) (hm : P.ideal^b' = ⊥) :
    weighted φ B Y f b = weighted φ B Y f b' := by
  rcases le_total b b' with h|h
  · exact weighted_stable φ B Y f hb h
  · exact (weighted_stable φ B Y f hm h).symm

abbrev volumes := weighted φ B Y (fun D => volumeSign D h t r s)
abbrev faces := weighted φ B Y (fun D => faceSign D h t r s)

theorem ordinary (hs : Even (h+r+(t+s)-1) ∨ Even (h+t)) (b : ℕ) :
    volumes φ B Y b = expansion φ B Y b ∧ faces φ B Y b = expansion φ B Y b := by
  simp only [volumes,faces,weighted,expansion,order,(ordinary_signs _ hs).1,
    (ordinary_signs _ hs).2,one_smul,and_self]

def regulatedAction (b : ℕ) (ε L : ℝ) : Response σ R :=
  G.regulatedW φ P.hbar B.word B.parity B.coeff b ε L +
    interaction G.odd P h t r s δ φ + (volumes φ B Y b).atCutoff ε L

def action (compat : G.fields.Compatible) (codim : 0 < r+s) (L : ℝ) : Response σ R :=
  G.effectiveAction φ P g compat (Nat.lt_of_lt_of_le codim (by omega)) L +
    interaction G.odd P h t r s δ φ + (volumes φ B Y P.bound).effective L

def regulatedAnomaly (b : ℕ) (ε L : ℝ) : Response σ R :=
  G.regulatedDefect φ P.hbar B.word B.parity B.coeff b ε L + (faces φ B Y b).anomalyAt ε L

def anomaly (compat : G.fields.Compatible) (codim : 0 < r+s) (L : ℝ) : Response σ R :=
  G.quantumDefect φ P g compat (Nat.lt_of_lt_of_le codim (by omega)) L +
    (faces φ B Y P.bound).anomaly L

include hc in
theorem stokes (b : ℕ) {ε L : ℝ} (hε : 0 < ε) (hle : ε ≤ L) :
    regulatedAnomaly φ B Y b ε L =
      IntegralSum.value (TestIntegral.lower ε L) (G.expansion φ P.hbar B.word B.parity B.coeff b) +
      (faces φ B Y b).lower ε L := by
  rw [regulatedAnomaly,G.regulatedDefect_eq _ _ _ _ _ _ hε hle,
    Graph.Defect.Series.stokes _ hc hε hle]

include hc in
theorem absolute (b : ℕ) {ε L : ℝ} (hε : 0 < ε) (he : ε < L) :
    (∀ d ∈ (G.expansion φ P.hbar B.word B.parity B.coeff b).support, TestIntegral.absolute ε L d) ∧
    (∀ d ∈ (volumes φ B Y b).support, d.absolute ε L) :=
  ⟨G.regulated_absolute φ P.hbar B.word B.parity B.coeff b hε he,
   fun d _ => d.integrable hc hε L⟩

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)

theorem cutoff {b : ℕ} (hb : P.ideal^b = ⊥) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (regulatedAction φ B Y b ε L)) (𝓝[>] 0)
      (𝓝 (p (action φ B Y hG hc L))) := by
  have hbulk := G.tendsto_action φ P g hG (by omega) B.word B.parity B.coeff hb
    B.degree_eq B.mem B.homogeneous B.presents hL p
  simp only [regulatedAction,action,volumes,map_add,independent φ B Y _ hb P.nil]
  exact (hbulk.add tendsto_const_nhds).add ((volumes φ B Y P.bound).limit p hc hL)

theorem small :
    Tendsto (fun L => p (action φ B Y hG hc L)) (𝓝[>] 0)
      (𝓝 (p (combined G P g δ φ))) := by
  have hbulk := G.action_small φ P g hG (by omega) p
  have hm := (volumes φ B Y P.bound).small p hc
  simp only [action,combined,map_add]
  simpa only [add_zero] using (hbulk.add
    (tendsto_const_nhds (x := p (interaction G.odd P h t r s δ φ)))).add hm

theorem anomaly_limit {L : ℝ} (hL : 0 < L) {b : ℕ} (hb : P.ideal^b = ⊥) :
    Tendsto (fun ε => p (regulatedAnomaly φ B Y b ε L)) (𝓝[>] 0)
      (𝓝 (p (anomaly φ B Y hG hc L))) := by
  have hbulk := G.tendsto_quantumDefect φ P g hG (by omega) L hL
    B.word B.parity B.coeff B.degree_eq B.mem B.homogeneous B.presents hb p
  simp only [regulatedAnomaly,anomaly,faces,map_add,independent φ B Y _ hb P.nil]
  exact hbulk.add ((faces φ B Y P.bound).anomaly_limit p hc hL)

end HTProof.Pairing.Defect.Oriented
end
