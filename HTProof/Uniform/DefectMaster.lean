module

public import HTProof.Uniform.DefectAction

/-!
# The master equation of a theory with a defect for each genus and number of traces

Layer D, for statements M3 and M6 of `SPEC.md`, section 8. For a pair of uniform couplings `g` of the bulk and `δ` on
the defect statements D2 to D4 of section 7 hold for each number `b` of traces, and for the part of each genus `k`
(`defectActionAt`, `defectAnomalyAt`), at all even parameters `λ_a` in the place of the `ν_a`.

* `tendsto_defectAction`, `tendsto_defectAnomaly`: the regulated sums converge without counterterms.
* `defectAction_small`: at small scales the effective action tends to the integral of `g` over the bulk plus that of `δ`
  over the defect.
* `defectAnomaly_variation`: the left side of the master equation is the derivative of the effective action along
  `(η_∞, η_(Y,∞))`, in Lean minus the coefficient of `θ` on the right. See the remark in `Master.lean`.
* `defectEta_eq_zero_iff`: both vector fields are zero if and only if the left side of the master equation is zero.
* `defectAction_ev_genus`, `defectAnomaly_ev_genus`, `defectRegulated_ev_genus`: the sums over the genus `k` and the
  number `b` of traces with the powers `ħ^(2k+b-1)`.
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

/-! ## Limits -/

section Limits

variable {τ : I → C} [Fintype I] (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P)
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)
  (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A) (b : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] (p : Response σ (Coeff C R) →ₗ[ℂ] V)
include hd hc hG hA hq hq'

section Cutoff

variable {f : TraceFamily q (h+r) (Coeff C R)} (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s)))
  (hg : f.sum G.odd = g.val) {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
  (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
  (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N) {L : ℝ} (hL : 0 < L)
include hf hg hf' hδ hN hL

/-- **D2 with a defect, for `b` traces.** The regulated sums converge without counterterms. -/
theorem tendsto_defectAction : Tendsto (fun ε => p (f.defectRegulated f' φ ψ N ε L b)) (𝓝[>] 0)
    (𝓝 (p (defectAction g δ φ ψ L b))) := by
  rw [defectAction_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ hN]
  have h1 := IntegralSum.cutoff (f.expansion (Names.self G) φ (wickOrder (h+r+(t+s))) N b) p (Defect.dim_pos hc) hL
  have h2 := IntegralSum.cutoff (f'.expansion (G := theory G.odd A r) (Names.defect G A)
    (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) (wickOrder (h+t)) N b) p hd hL
  have h3 := Series.limit (f.mixedExpansion G A f' (ambientTest _ _ φ ψ) (wickOrientation h t r s) N b) p hc hL
  have h4 := (h1.add h2).add h3
  simp only [← map_add] at h4
  exact h4

/-- The regulated left sides of the master equation converge. -/
theorem tendsto_defectAnomaly : Tendsto (fun ε => p (f.defectRegulatedAnomaly f' φ ψ N ε L b)) (𝓝[>] 0)
    (𝓝 (p (defectAnomaly g δ φ ψ L b))) := by
  rw [defectAnomaly_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ hN]
  have h1 := IntegralSum.ward (f.expansion (Names.self G) φ (masterOrder (h+r+(t+s))) N b) p (Defect.dim_pos hc) hL
  have h2 := IntegralSum.ward (f'.expansion (G := theory G.odd A r) (Names.defect G A)
    (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) (masterOrder (h+t)) N b) p hd hL
  have h3 := Series.anomaly_limit (f.mixedExpansion G A f' (ambientTest _ _ φ ψ) (masterOrientation h t r s) N b) p hc
    hL
  have h4 := (h1.add h2).add h3
  simp only [← map_add] at h4
  exact h4

end Cutoff

/-- **D2 at small scales, with a defect.** For `L → 0` the part of the effective action with `b` traces tends to the
integral of the terms of `g` with `b` words over the bulk plus that of the terms of `δ` with `b` words over the
defect. -/
theorem defectAction_small : Tendsto (fun L => p (defectAction g δ φ ψ L b)) (𝓝[>] 0)
    (𝓝 (p (wordIntegral (G.matrices q τ) (Names.self G) φ g.val b +
      wordIntegral (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A)
        (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) δ.val b))) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  obtain ⟨f', hf', hδ⟩ := δ.exists_family
  let N := f.vertexBound P
  have h1 := value_bare (Names.self G) φ f (wickOrder (h+r+(t+s))) N
  have h2 := value_bare (G := theory G.odd A r) (Names.defect G A) (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) f'
    (wickOrder (h+t)) N
  rw [wickOrder_zero, one_smul, hg] at h1
  rw [wickOrder_zero, one_smul, hδ] at h2
  rw [← h1, ← h2]
  have h3 := IntegralSum.small (f.expansion (Names.self G) φ (wickOrder (h+r+(t+s))) N b) p (Defect.dim_pos hc)
  have h4 := IntegralSum.small (f'.expansion (G := theory G.odd A r) (Names.defect G A)
    (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) (wickOrder (h+t)) N b) p hd
  have h5 := Series.small (f.mixedExpansion G A f' (ambientTest _ _ φ ψ) (wickOrientation h t r s) N b) p hc
  have h6 := (h3.add h4).add h5
  rw [add_zero] at h6
  simp only [← map_add] at h6
  refine Tendsto.congr' ?_ h6
  filter_upwards [self_mem_nhdsWithin] with L hL
  rw [defectAction_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ le_rfl]
  rfl

end Limits

/-! ## The master equation -/

section Master

variable (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A) (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) {τ : I → C} [Fintype I]
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J) {L : ℝ}
    (hL : 0 < L)
include hd hc hG hA hq hq' hL

theorem defectAction_blockField {K : Type} [Fintype K] (χ₀ : K → C) (n : ℕ) :
    defectAction g δ (blockField χ₀ n φ) (blockField χ₀ n ψ) L = scaleWords n (defectAction g δ φ ψ L) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  obtain ⟨f', hf', hδ⟩ := δ.exists_family
  rw [defectAction_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ le_rfl,
    defectAction_eq g δ _ _ hd hc hG hA hq hq' hL hf hg hf' hδ le_rfl, TraceFamily.defectAction_block χ₀ n _ _ φ ψ _
      hd hc hL]

theorem defectAnomaly_blockField {K : Type} [Fintype K] (χ₀ : K → C) (n : ℕ) :
    defectAnomaly g δ (blockField χ₀ n φ) (blockField χ₀ n ψ) L = scaleWords n (defectAnomaly g δ φ ψ L) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  obtain ⟨f', hf', hδ⟩ := δ.exists_family
  rw [defectAnomaly_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ le_rfl,
    defectAnomaly_eq g δ _ _ hd hc hG hA hq hq' hL hf hg hf' hδ le_rfl,
    TraceFamily.defectAnomaly_block χ₀ n _ _ φ ψ _ hd hc hL]

/-- The value of the effective action at `(g + θ η_∞(g), δ + θ η_(Y,∞)(g, δ))`. -/
theorem defectAction_shift_value (ħ : R) (he : P.parity ħ = ħ) : (coeff P.parity).lTensor _
    (FiniteCoupling.action (P := (P.atLoop ħ he).extend) φ ψ ((G.matrices q τ).shiftCoupling (P.atLoop ħ he)
      (g.ev τ ħ he)
      (bulkEta (matrices_compatible q τ hG) (Defect.dim_pos hc) (g.ev τ ħ he)))
        ((δ.ev τ ħ he).shift (FiniteCoupling.eta hd hc (g.ev τ ħ he) (δ.ev τ ħ he))) L) =
      boundaryTotal (P.atLoop ħ he) (sizes τ) (thetaPart P (defectAction (g.shift (eta (Defect.dim_pos hc) hG hq g))
        (δ.shift (defectEta hd hc hA hq hq' g δ)) φ ψ L)) := by
  let Q := P.atLoop ħ he
  refine Eq.trans ?_ (boundaryTotal_mapWordsBy (P := Q.extend) (P' := Q) (coeff_hbar Q) (sizes τ)
    (defectAction (g.shift (eta (Defect.dim_pos hc) hG hq g)) (δ.shift (defectEta hd hc hA hq hq' g δ)) φ ψ L)).symm
  refine congrArg _ (Eq.trans ?_ (defectAction_ev (P := P.extend) (g.shift (eta (Defect.dim_pos hc) hG hq g))
    (δ.shift (defectEta hd hc hA hq hq' g δ)) φ ψ hd hc hG hA hq hq' hL (base P.parity ħ) Q.extend.even))
  rw [shift_ev hc hG hq g τ ħ he, defectShift_ev hd hc hA hq hq' g δ τ ħ he]
  rfl

/-- **D3 with a defect, for each number of traces.** The left side of the master equation is minus the coefficient of
`θ` on the right in the effective action at `(g + θ η_∞(g), δ + θ η_(Y,∞)(g, δ))`. -/
theorem defectAnomaly_variation : defectAnomaly g δ φ ψ L =
    -thetaPart P (defectAction (g.shift (eta (Defect.dim_pos hc) hG hq g))
      (δ.shift (defectEta hd hc hA hq hq' g δ)) φ ψ L) := by
  refine eq_neg_iff_add_eq_zero.mpr (eq_zero_of_blockTypes P τ _ fun n K _ χ₀ ħ _ => ?_)
  rw [map_add, ← mapWordsBy_scale, ← defectAnomaly_blockField hd hc hG hA hq hq' g δ φ ψ hL χ₀ n,
    ← defectAction_blockField hd hc hG hA hq hq' _ _ φ ψ hL χ₀ n, map_add]
  let φ' := blockField χ₀ n φ
  let ψ' := blockField χ₀ n ψ
  have h1 := defectAnomaly_ev g δ φ' ψ' hd hc hG hA hq hq' hL (algebraMap ℂ R ħ) (P.parity.commutes ħ)
  have h2 := defectAction_shift_value hd hc hG hA hq hq' g δ φ' ψ' hL (algebraMap ℂ R ħ) (P.parity.commutes ħ)
  refine (congrArg₂ (· + ·) h1.symm h2.symm).trans ?_
  have h3 := (Defect.offShell (G.matrices q (blockTypes τ χ₀ n)) (A.matrices q' (blockTypes τ χ₀ n)) hd hc
    (matrices_compatible q _ hG) (matrices_compatible q' _ hA) (P.atLoop (algebraMap ℂ R ħ) (P.parity.commutes ħ))
      (g.ev _ _ (P.parity.commutes ħ)) (δ.ev _ _ (P.parity.commutes ħ))).ward φ' ψ' L hL
  rw [h3]
  exact neg_add_cancel _

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
/-- **D4 with a defect, for each number of traces.** Both vector fields are zero at `(g, δ)` if and only if the left
side of the master equation is zero, for all finite sets of indices, all test fields and all numbers of traces, at one
scale `L > 0`. -/
theorem defectEta_eq_zero_iff : eta (Defect.dim_pos hc) hG hq g = 0 ∧ defectEta hd hc hA hq hq' g δ = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → C) ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J),
        defectAnomaly g δ φ ψ L = 0 := by
  refine (defectSolution_iff hd hc hA hq hq' hG g δ).trans ⟨fun h1 I _ τ σ J _ _ _ φ ψ => ?_, fun h1 I _ τ ħ he => ?_⟩
  · refine eq_zero_of_blockTypes P τ _ fun n K _ χ₀ ħ _ => ?_
    rw [← defectAnomaly_blockField hd hc hG hA hq hq' g δ φ ψ hL χ₀ n]
    refine (defectAnomaly_ev g δ (blockField χ₀ n φ) (blockField χ₀ n ψ) hd hc hG hA hq hq' hL (algebraMap ℂ R ħ)
      (P.parity.commutes ħ)).symm.trans ?_
    exact (Defect.solution_iff _ _ hd hc (matrices_compatible q _ hG) (matrices_compatible q' _ hA) _ _ _ L hL).mp
      (h1 _ _ _ (P.parity.commutes ħ)) _ _
  · refine (Defect.solution_iff _ _ hd hc (matrices_compatible q _ hG) (matrices_compatible q' _ hA) _ _ _ L hL).mpr ?_
    intro σ J _ _ _ φ ψ
    rw [defectAnomaly_ev g δ φ ψ hd hc hG hA hq hq' hL ħ he, h1 I τ φ ψ, map_zero]

end Master

/-! ## The parts of each genus -/

section Genus

variable (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A) (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) {τ : I → C} [Fintype I]
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)

/-- **The part `W^L_{k,b}(g,δ;λ)(φ,ψ)` of the effective action** of the genus `k` with `b` traces, for a theory with a
defect. -/
def defectActionAt (L : ℝ) (l : C → {r : R // P.parity r = r}) (k b : ℕ) : Response σ R :=
  partAt P l k b (defectAction g δ φ ψ L)

/-- The part of the left side of the master equation of the genus `k` with `b` traces, for a theory with a defect. -/
def defectAnomalyAt (L : ℝ) (l : C → {r : R // P.parity r = r}) (k b : ℕ) : Response σ R :=
  partAt P l k b (defectAnomaly g δ φ ψ L)

/-- There is no part without traces. -/
theorem defectActionAt_zero (L : ℝ) (l : C → {r : R // P.parity r = r}) (k : ℕ) :
    defectActionAt g δ φ ψ L l k 0 = 0 := by
  rw [defectActionAt, partAt_apply, defectAction, TraceFamily.defectAction, TraceFamily.defectSum_zero, map_zero,
    Finsupp.zero_apply, map_zero]

/-- There is no part without traces. -/
theorem defectAnomalyAt_zero (L : ℝ) (l : C → {r : R // P.parity r = r}) (k : ℕ) :
    defectAnomalyAt g δ φ ψ L l k 0 = 0 := by
  rw [defectAnomalyAt, partAt_apply, defectAnomaly, TraceFamily.defectAnomaly, TraceFamily.defectSum_zero, map_zero,
    Finsupp.zero_apply, map_zero]

include hq hq' in
/-- **M3 with a cutoff, by genus and number of traces**, for a theory with a defect. -/
theorem defectRegulated_ev_genus (f : TraceFamily q (h+r) (Coeff C R))
  (f' : TraceFamily (defectTypes q q' r) h (Coeff C R))
    (P : Parameters R) (N : ℕ) (ε L : ℝ) :
    Finite.regulated φ ψ P.hbar (f.expand (Names.self G) P) (f'.expand (Names.defect G A) P) N ε L =
      ∑ᶠ x : ℕ × ℕ, (LinearMap.mulLeft ℂ (P.hbar ^ (2 * x.1 + (x.2 - 1)))).lTensor _
        (partAt P (boundarySizes P (sizes τ)) x.1 x.2 (f.defectRegulated f' φ ψ N ε L)) := by
  rw [defectRegulated_ev φ ψ N hq hq' P ε L, boundaryTotal_eq_finsum]

variable {L : ℝ} (hL : 0 < L)
include hd hc hG hA hq hq' hL

/-- **M3 for pairs: the values by genus and number of traces.** For every even `ħ` the effective action of the theory
of the matrix entries with its defect is the sum over `k` and `b` of `ħ^(2k+b-1) W^L_{k,b}(g,δ; ħ N)(φ,ψ)`. Only
finitely many terms are not zero. -/
theorem defectAction_ev_genus (ħ : R) (he : P.parity ħ = ħ) :
    FiniteCoupling.action φ ψ (g.ev τ ħ he) (δ.ev τ ħ he) L =
      ∑ᶠ x : ℕ × ℕ, (LinearMap.mulLeft ℂ (ħ ^ (2 * x.1 + (x.2 - 1)))).lTensor _
        (defectActionAt g δ φ ψ L (boundarySizes (P.atLoop ħ he) (sizes τ)) x.1 x.2) := by
  rw [defectAction_ev g δ φ ψ hd hc hG hA hq hq' hL ħ he, boundaryTotal_eq_finsum]
  rfl

/-- The values of the left side of the master equation by genus and number of traces. -/
theorem defectAnomaly_ev_genus (ħ : R) (he : P.parity ħ = ħ) :
    FiniteCoupling.anomaly φ ψ (g.ev τ ħ he) (δ.ev τ ħ he) L =
      ∑ᶠ x : ℕ × ℕ, (LinearMap.mulLeft ℂ (ħ ^ (2 * x.1 + (x.2 - 1)))).lTensor _
        (defectAnomalyAt g δ φ ψ L (boundarySizes (P.atLoop ħ he) (sizes τ)) x.1 x.2) := by
  rw [defectAnomaly_ev g δ φ ψ hd hc hG hA hq hq' hL ħ he, boundaryTotal_eq_finsum]
  rfl

variable (l : C → {r : R // P.parity r = r}) (k b : ℕ)

section Limits

variable {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
  (p : Response σ R →ₗ[ℂ] W)

/-- **D2 with a defect**, for the part of the genus `k` with `b` traces. -/
theorem tendsto_defectActionAt {f : TraceFamily q (h+r) (Coeff C R)}
    (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s))) (hg : f.sum G.odd = g.val)
    {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
    (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N) :
    Tendsto (fun ε => p (partAt P l k b (f.defectRegulated f' φ ψ N ε L))) (𝓝[>] 0)
      (𝓝 (p (defectActionAt g δ φ ψ L l k b))) :=
  tendsto_defectAction g δ φ ψ hd hc hG hA hq hq' b (p.comp (((Boundary.at P l).toLinearMap.lTensor _).comp
    ((Finsupp.lapply k).comp (genusExpansion (V := Grassmann σ)).toLinearMap))) hf hg hf' hδ hN hL

/-- The part of the regulated left side of the master equation of the genus `k` with `b` traces converges. -/
theorem tendsto_defectAnomalyAt {f : TraceFamily q (h+r) (Coeff C R)}
    (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s))) (hg : f.sum G.odd = g.val)
    {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
    (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
    (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N) :
    Tendsto (fun ε => p (partAt P l k b (f.defectRegulatedAnomaly f' φ ψ N ε L))) (𝓝[>] 0)
      (𝓝 (p (defectAnomalyAt g δ φ ψ L l k b))) :=
  tendsto_defectAnomaly g δ φ ψ hd hc hG hA hq hq' b (p.comp (((Boundary.at P l).toLinearMap.lTensor _).comp
    ((Finsupp.lapply k).comp (genusExpansion (V := Grassmann σ)).toLinearMap))) hf hg hf' hδ hN hL

omit hL in
/-- **D2 at small scales, with a defect**, for the part of the genus `k` with `b` traces. -/
theorem defectActionAt_small : Tendsto (fun L => p (defectActionAt g δ φ ψ L l k b)) (𝓝[>] 0)
    (𝓝 (p (partAt P l k b (wordIntegral (G.matrices q τ) (Names.self G) φ g.val +
      wordIntegral (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A)
        (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) δ.val)))) :=
  defectAction_small g δ φ ψ hd hc hG hA hq hq' b (p.comp (((Boundary.at P l).toLinearMap.lTensor _).comp
    ((Finsupp.lapply k).comp (genusExpansion (V := Grassmann σ)).toLinearMap)))

end Limits

/-- **D3 with a defect**, for the part of the genus `k` with `b` traces. -/
theorem defectAnomalyAt_variation : defectAnomalyAt g δ φ ψ L l k b = -(coeff P.parity).lTensor _
    (defectActionAt (g.shift (eta (Defect.dim_pos hc) hG hq g)) (δ.shift (defectEta hd hc hA hq hq' g δ)) φ ψ L
      (includeEven P l) k b) := by
  refine (congrArg (partAt P l k b) (defectAnomaly_variation hd hc hG hA hq hq' g δ φ ψ hL)).trans ?_
  exact (map_neg (partAt P l k b) _).trans (congrArg Neg.neg (partAt_theta l k b _))

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
/-- **D4 with a defect**, for all parts. Both vector fields are zero at `(g, δ)` if and only if the parts of the left
side of the master equation are zero for all `k` and `b`, all finite sets of indices, all test fields and all even
`λ_a`, at one scale `L > 0`. -/
theorem defectEta_eq_zero_iff_anomalyAt : eta (Defect.dim_pos hc) hG hq g = 0 ∧ defectEta hd hc hA hq hq' g δ = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → C) ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)
      (l : C → {r : R // P.parity r = r}) (k b : ℕ), defectAnomalyAt g δ φ ψ L l k b = 0 := by
  refine (defectEta_eq_zero_iff hd hc hG hA hq hq' g δ hL).trans (forall_congr' fun I =>
    ⟨fun h1 _ τ σ J _ _ _ φ ψ l k b => ?_,
    fun h1 => ?_⟩)
  · rw [defectAnomalyAt, h1 τ φ ψ, map_zero]
  · intro _ τ σ J _ _ _ φ ψ
    exact eq_zero_of_partAt P _ fun l k b => h1 τ φ ψ _ k b

end Genus

end HTProof.Uniform
end
