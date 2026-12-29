module

public import HTProof.Fields.DefectPhase
public import HTProof.Fields.DefectSeparation

/-!
# The action and the anomaly with the signs of the volume and of the faces

Layer F, for statement D8 of `SPEC.md`, section 7, for a defect without fields of its own. These are
auxiliary sums over graphs with the signs `volumeSign` and `faceSign`, for which the terms of the
contracted graphs match. They are not the sums of D8, which have the signs of Wick's theorem.
`OrientedWickTheory.lean` writes those as combinations of the sums here. If the dimension of the
bulk is odd or that of the defect even, both signs are one (`ordinary_signs`).

* `action` is the action at the scale `L`: the action of the bulk theory, the coupling on the
  defect, and the sum over the connected graphs with a vertex on the defect and an edge.
  `regulatedAction` is the same with the times of the edges in `[ε, L]`.
* `anomaly` and `regulatedAnomaly` are the sums over the upper faces of the graphs and over the
  terms with the differentials of the test fields, with their signs. With a cutoff the anomaly is
  the sum over the lower faces (`stokes`).
* `cutoff`: the limit of the action for `ε → 0` exists, without counterterms. `small`: for `L → 0`
  the action tends to `I_g + ∫_Y δ`. `anomaly_limit`: the limit of the anomaly for `ε → 0` exists.

The limits are taken after any linear map `p` from the space `Response σ R` of the values to a
topological vector space.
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

/-- A factor for each graph, which depends on the number of the vertices and on the set of those on
the defect. -/
abbrev Weight := ∀ {n : ℕ}, Finset (Fin n) → ℂ

/-- The sum over the connected graphs with a vertex on the defect and with at least two and fewer
than `b` vertices, where a graph has the factor `f D` for the set `D` of its vertices on the
defect. -/
def weighted (f : Weight) (b : ℕ) : Mixed h t r s σ R :=
  ∑ k ∈ Finset.range (b-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, f (marked e) • tuple φ B Y e

/-- The sum over the graphs with the factor `f` does not change for a larger bound `b'`, if the
`b`-th power of the ideal of the parameters is zero. -/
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

/-- The sum does not depend on the bound, as long as the power of the ideal of the parameters with
this exponent is zero. -/
theorem independent (f : Weight) {b b' : ℕ} (hb : P.ideal^b = ⊥) (hm : P.ideal^b' = ⊥) :
    weighted φ B Y f b = weighted φ B Y f b' := by
  rcases le_total b b' with h|h
  · exact weighted_stable φ B Y f hb h
  · exact (weighted_stable φ B Y f hm h).symm

/-- The sum over the graphs with the sign `volumeSign`, for the action. -/
abbrev volumes := weighted φ B Y (fun D => volumeSign D h t r s)
/-- The sum over the graphs with the sign `faceSign`, for the anomaly. -/
abbrev faces := weighted φ B Y (fun D => faceSign D h t r s)

/-- If the dimension of the bulk is odd or the dimension of the defect is even, both sums are the
sum `expansion` without these signs. -/
theorem ordinary (hs : Even (h+r+(t+s)-1) ∨ Even (h+t)) (b : ℕ) :
    volumes φ B Y b = expansion φ B Y b ∧ faces φ B Y b = expansion φ B Y b := by
  simp only [volumes,faces,weighted,expansion,order,(ordinary_signs _ hs).1,
    (ordinary_signs _ hs).2,one_smul,and_self]

/-- The action with the times of the edges in `[ε, L]`. The graphs have fewer than `b` vertices. -/
def regulatedAction (b : ℕ) (ε L : ℝ) : Response σ R :=
  G.regulatedW φ P.hbar B.word B.parity B.coeff b ε L +
    interaction G.odd P h t r s δ φ + (volumes φ B Y b).atCutoff ε L

/-- **The action at the scale `L`**, without a cutoff. -/
def action (compat : G.fields.Compatible) (codim : 0 < r+s) (L : ℝ) : Response σ R :=
  G.effectiveAction φ P g compat (Nat.lt_of_lt_of_le codim (by omega)) L +
    interaction G.odd P h t r s δ φ + (volumes φ B Y P.bound).effective L

/-- The anomaly with the times of the edges in `[ε, L]`. The graphs have fewer than `b` vertices. -/
def regulatedAnomaly (b : ℕ) (ε L : ℝ) : Response σ R :=
  G.regulatedDefect φ P.hbar B.word B.parity B.coeff b ε L + (faces φ B Y b).anomalyAt ε L

/-- **The anomaly at the scale `L`**, without a cutoff. -/
def anomaly (compat : G.fields.Compatible) (codim : 0 < r+s) (L : ℝ) : Response σ R :=
  G.quantumDefect φ P g compat (Nat.lt_of_lt_of_le codim (by omega)) L +
    (faces φ B Y P.bound).anomaly L

include hc in
/-- By Stokes' theorem the anomaly with a cutoff is the sum of the integrals over the lower
faces. -/
theorem stokes (b : ℕ) {ε L : ℝ} (hε : 0 < ε) (hle : ε ≤ L) :
    regulatedAnomaly φ B Y b ε L =
      IntegralSum.value (TestIntegral.lower ε L) (G.expansion φ P.hbar B.word B.parity B.coeff b) +
      (faces φ B Y b).lower ε L := by
  rw [regulatedAnomaly,G.regulatedDefect_eq _ _ _ _ _ _ hε hle,
    Graph.Defect.Series.stokes _ hc hε hle]

include hc in
/-- All integrals in the action with a cutoff converge absolutely. -/
theorem absolute (b : ℕ) {ε L : ℝ} (hε : 0 < ε) (he : ε < L) :
    (∀ d ∈ (G.expansion φ P.hbar B.word B.parity B.coeff b).support, TestIntegral.absolute ε L d) ∧
    (∀ d ∈ (volumes φ B Y b).support, d.absolute ε L) :=
  ⟨G.regulated_absolute φ P.hbar B.word B.parity B.coeff b hε he,
   fun d _ => d.integrable hc hε L⟩

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)

/-- **The action with the cutoff `ε`** tends for `ε → 0` to the action at the scale `L`. No
counterterm is needed. -/
theorem cutoff {b : ℕ} (hb : P.ideal^b = ⊥) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (regulatedAction φ B Y b ε L)) (𝓝[>] 0)
      (𝓝 (p (action φ B Y hG hc L))) := by
  have hbulk := G.tendsto_action φ P g hG (by omega) B.word B.parity B.coeff hb
    B.degree_eq B.mem B.homogeneous B.presents hL p
  simp only [regulatedAction,action,volumes,map_add,independent φ B Y _ hb P.nil]
  exact (hbulk.add tendsto_const_nhds).add ((volumes φ B Y P.bound).limit p hc hL)

/-- **The action at the scale `L`** tends for `L → 0` to the functional `I_g + ∫_Y δ`. -/
theorem small :
    Tendsto (fun L => p (action φ B Y hG hc L)) (𝓝[>] 0)
      (𝓝 (p (combined G P g δ φ))) := by
  have hbulk := G.action_small φ P g hG (by omega) p
  have hm := (volumes φ B Y P.bound).small p hc
  simp only [action,combined,map_add]
  simpa only [add_zero] using (hbulk.add
    (tendsto_const_nhds (x := p (interaction G.odd P h t r s δ φ)))).add hm

/-- **The anomaly with the cutoff `ε`** tends for `ε → 0` to the anomaly at the scale `L`. -/
theorem anomaly_limit {L : ℝ} (hL : 0 < L) {b : ℕ} (hb : P.ideal^b = ⊥) :
    Tendsto (fun ε => p (regulatedAnomaly φ B Y b ε L)) (𝓝[>] 0)
      (𝓝 (p (anomaly φ B Y hG hc L))) := by
  have hbulk := G.tendsto_quantumDefect φ P g hG (by omega) L hL
    B.word B.parity B.coeff B.degree_eq B.mem B.homogeneous B.presents hb p
  simp only [regulatedAnomaly,anomaly,faces,map_add,independent φ B Y _ hb P.nil]
  exact hbulk.add ((faces φ B Y P.bound).anomaly_limit p hc hL)

end HTProof.Pairing.Defect.Oriented
end
