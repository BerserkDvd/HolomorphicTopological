module

public import HTProof.Uniform.SingletDefectAction
public import HTProof.Uniform.SingletSmallScale

/-!
# The master equation of a theory with a defect and with fields without indices

Layer D, for statements M3, M6 and M8 of `SPEC.md`, section 8. For a pair of uniform couplings with singlets, `g` of
the bulk and `δ` on the defect, statements D2 to D4 of section 7 hold for each number `m` of words and each number `n`
of singlets among them.

* `tendsto_singletDefectAction`, `tendsto_singletDefectAnomaly`: the regulated sums converge without counterterms.
* `singletDefectAction_small`: at small scales the effective action tends to the integral of `g` over the bulk plus that
  of `δ` over the defect.
* `singletDefectAnomaly_variation`: the left side of the master equation is the derivative of the effective action along
  `(η^o_∞, η^o_(Y,∞))`, in Lean minus the coefficient of `θ` on the right. See the remark in `Master.lean`.
* `singletDefectEta_eq_zero_iff`: both vector fields are zero if and only if the left side of the master equation is
  zero for all finite sets of indices with one index of the type `o`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect.Intrinsic Graph TensorProduct Filter Topology
open Graph.Defect.Intrinsic (Diagram Series)
open Strings.Lines (Typed sizes)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι ι' C I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ} {q : Types ι C}
  {q' : Types ι' C} {R : Type} [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)} {A : PairingData ι' h t}
  {P : Parameters R} {o : C}

/-! ## Limits -/

section Limits

variable {τ : I → C} [Fintype I] (g : SingletSpace q o G P (h+r+(t+s))) (δ : SingletDefectSpace q q' o G A P)
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)
  (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A) (x : ℕ × ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] (p : Response σ (Coeff C R) →ₗ[ℂ] V)
include hd hc hG hA hq hq'

section Cutoff

variable {f : TraceFamily q (h+r) (Coeff C R)} (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s)))
  (hg : f.sum G.odd = g.val) {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
  (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
  (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N) {L : ℝ} (hL : 0 < L)
include hf hg hf' hδ hN hL

/-- **D2 with a defect and singlets.** For each number of words and singlets the regulated sums converge without
counterterms. -/
theorem tendsto_singletDefectAction : Tendsto (fun ε => p (partsAtOne o (f.singletRegulated o f' φ ψ N ε L) x)) (𝓝[>] 0)
    (𝓝 (p (singletDefectAction g δ φ ψ L x))) := by
  rw [singletDefectAction_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ hN]
  let u := p.comp (mapAtOne o)
  have h1 := IntegralSum.cutoff (f.singletExpansion o (Names.self G) φ (wickOrder (h+r+(t+s))) N x) u
    (Defect.dim_pos hc) hL
  have h2 := IntegralSum.cutoff (f'.singletExpansion (G := theory G.odd A r) o (Names.defect G A)
    (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) (wickOrder (h+t)) N x) u hd hL
  have h3 := Series.limit (f.singletMixedExpansion o G A f' (ambientTest _ _ φ ψ) (wickOrientation h t r s) N x) u hc
    hL
  have h4 := (h1.add h2).add h3
  simp only [← map_add] at h4
  exact h4

/-- The regulated left sides of the master equation converge. -/
theorem tendsto_singletDefectAnomaly : Tendsto (fun ε => p (partsAtOne o (f.singletRegulatedAnomaly o f' φ ψ N ε L) x))
    (𝓝[>] 0) (𝓝 (p (singletDefectAnomaly g δ φ ψ L x))) := by
  rw [singletDefectAnomaly_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ hN]
  let u := p.comp (mapAtOne o)
  have h1 := IntegralSum.ward (f.singletExpansion o (Names.self G) φ (masterOrder (h+r+(t+s))) N x) u
    (Defect.dim_pos hc) hL
  have h2 := IntegralSum.ward (f'.singletExpansion (G := theory G.odd A r) o (Names.defect G A)
    (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) (masterOrder (h+t)) N x) u hd hL
  have h3 := Series.anomaly_limit (f.singletMixedExpansion o G A f' (ambientTest _ _ φ ψ) (masterOrientation h t r s) N
    x) u hc hL
  have h4 := (h1.add h2).add h3
  simp only [← map_add] at h4
  exact h4

end Cutoff

/-- **D2 at small scales, with a defect and singlets.** For `L → 0` the part of the effective action with `m` words,
among them `n` singlets, tends to the integral of the terms of `g` with these numbers over the bulk plus that of the
terms of `δ` with these numbers over the defect. -/
theorem singletDefectAction_small : Tendsto (fun L => p (singletDefectAction g δ φ ψ L x)) (𝓝[>] 0)
    (𝓝 (p (singletIntegral o (G.matrices q τ) (Names.self G) φ g.val x +
      singletIntegral o (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A)
        (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) δ.val x))) := by
  obtain ⟨f, hf, -, -, hg⟩ := g.exists_family
  obtain ⟨f', hf', -, -, hδ⟩ := δ.exists_family
  let N := f.vertexBound P
  let u := p.comp (mapAtOne o)
  have h1 := value_bare_singlets o (Names.self G) φ f (wickOrder (h+r+(t+s))) N
  have h2 := value_bare_singlets (G := theory G.odd A r) o (Names.defect G A)
    (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) f' (wickOrder (h+t)) N
  rw [wickOrder_zero, one_smul, hg] at h1
  rw [wickOrder_zero, one_smul, hδ] at h2
  have h3 := IntegralSum.small (f.singletExpansion o (Names.self G) φ (wickOrder (h+r+(t+s))) N x) u
    (Defect.dim_pos hc)
  have h4 := IntegralSum.small (f'.singletExpansion (G := theory G.odd A r) o (Names.defect G A)
    (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) (wickOrder (h+t)) N x) u hd
  have h5 := Series.small (f.singletMixedExpansion o G A f' (ambientTest _ _ φ ψ) (wickOrientation h t r s) N x) u hc
  have h6 := (h3.add h4).add h5
  rw [add_zero] at h6
  simp only [← map_add] at h6
  rw [← singletCouplings_atOne g.2, ← singletCouplings_atOne δ.2, ← partsAtOne_integral, ← partsAtOne_integral, ← h1,
    ← h2]
  refine Tendsto.congr' ?_ (h6.trans (le_of_eq (congrArg _ (congrArg p (map_add (mapAtOne o) _ _)))))
  filter_upwards [self_mem_nhdsWithin] with L hL
  rw [singletDefectAction_eq g δ φ ψ hd hc hG hA hq hq' hL hf hg hf' hδ le_rfl]
  rfl

end Limits

/-! ## The master equation -/

section Master

variable (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A) (hs : SingletType q o) (hs' : SingletType q' o) (g : SingletSpace q o G P (h+r+(t+s)))
  (δ : SingletDefectSpace q q' o G A P) {L : ℝ} (hL : 0 < L)
include hL

/-- **D3 with a defect and singlets.** For each number of words and singlets the left side of the master equation is
minus the coefficient of `θ` on the right in the effective action at `(g + θ η^o_∞(g), δ + θ η^o_(Y,∞)(g, δ))`. -/
theorem singletDefectAnomaly_variation {τ : I → C} [Fintype I] (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J)
    (ψ : TestField (A.matrices q' τ).odd h t σ J) : singletDefectAnomaly g δ φ ψ L =
      -partsTheta P (singletDefectAction (g.shift (singletEta (Defect.dim_pos hc) hG hq hs g))
        (δ.shift (singletDefectEta hd hc hA hq hq' hs hs' g δ)) φ ψ L) := by
  have h1 : (δ.shift (singletDefectEta hd hc hA hq hq' hs hs' g δ)).toSpace =
      DefectSpace.atOne o (δ.toSpace.shift (defectEta hd hc hA hq hq' g.toSpace δ.toSpace)) :=
    (atOne_defectShift δ _).symm
  rw [singletDefectAnomaly, sortedDefectAnomaly_variation g.toSpace δ.toSpace φ ψ hd hc hG hA hq hq' hL,
    singletDefectAction, h1, atOne_shift_eta hq hs hG,
    sortedDefectAction_atOne (P := P.extend) _ _ φ ψ hd hc hG hA hq hq' hL, ← partsAtOne_theta]
  exact map_neg (partsAtOne o) _

omit [LinearOrder σ] [Fintype σ] [Fintype J] hL in
/-- A coupling `g + θ 0` is presented by the words of `g`. -/
theorem presents_shift_zero {ι A R : Type} [Ring R] [Algebra ℂ R] {q : Types ι A} {odd : ι → Bool} {H d d' : ℕ}
    {P : Parameters R} {free : ι → Prop} {f : TraceFamily q H (Coeff A R)} (hf : f.Good odd P free d)
    {y : Classes odd H ⊗[ℂ] Coeff A R} (hy : f.sum odd = y) {z : Classes odd H ⊗[ℂ] Coeff A R} (hz : z = 0) :
    (f.map (Coeff.base A P)).Good odd P.extend free d ∧ (f.map (Coeff.base A P)).sum odd =
      (Coeff.mapBy (base P.parity).toLinearMap).lTensor _ y +
        (-1 : ℂ) ^ d' • (Coeff.mapBy (timesTheta P)).lTensor _ z := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨h3, h4, h5⟩ := hf i
    refine ⟨h3, ?_, h5.imp_left Coeff.base_mem⟩
    change Coeff.parity A P.extend (Coeff.base A P (f.coeff i)) = _ • Coeff.base A P (f.coeff i)
    rw [Coeff.parity_base, h4, map_smul]
    rfl
  · rw [hz, map_zero, smul_zero, add_zero]
    exact (f.sum_map (Coeff.mapBy (base P.parity).toLinearMap)).trans (congrArg _ hy)

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
/-- **D4 with a defect and singlets.** Both vector fields are zero at `(g, δ)` if and only if the left side of the
master equation is zero for all numbers of words and singlets, for all finite sets of indices with one index of the
type `o` and all test fields, at one scale `L > 0`. -/
theorem singletDefectEta_eq_zero_iff : singletEta (Defect.dim_pos hc) hG hq hs g = 0 ∧
    singletDefectEta hd hc hA hq hq' hs hs' g δ = 0 ↔
      ∀ (I : Type) [Fintype I] (τ : I → C), sizes τ o = 1 → ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J]
        (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J),
          singletDefectAnomaly g δ φ ψ L = 0 := by
  constructor
  · rintro ⟨h1, h2⟩ I _ τ _ σ J _ _ _ φ ψ
    -- the couplings `g + θ 0` and `δ + θ 0` do not contain `θ`
    obtain ⟨f, hf, -, -, hg⟩ := g.exists_family
    obtain ⟨f', hf', -, -, hδ⟩ := δ.exists_family
    obtain ⟨h3, h4⟩ := presents_shift_zero (d' := h+r+(t+s)+1) hf hg (congrArg Subtype.val h1)
    obtain ⟨h5, h6⟩ := presents_shift_zero (d' := h+t+1) hf' hδ (congrArg Subtype.val h2)
    rw [singletDefectAnomaly_variation hd hc hG hA hq hq' hs hs' g δ hL φ ψ, singletDefectAction_eq (P := P.extend)
      (g.shift (singletEta (Defect.dim_pos hc) hG hq hs g)) (δ.shift (singletDefectEta hd hc hA hq hq' hs hs' g δ)) φ ψ
        hd hc hG hA hq hq' hL h3 h4 h5 h6 le_rfl, ← partsAtOne_theta]
    rw [TraceFamily.singletDefectAction, theta_singletDefectSum, map_zero]
    exact neg_zero
  · intro h1
    refine (singletDefectSolution_iff hd hc hA hq hq' hs hs' hG g δ).mpr fun I _ τ κ hκ hτ => ?_
    refine (Defect.solution_iff _ _ hd hc (matrices_compatible q _ hG) (matrices_compatible q' _ hA) _ _ _ L hL).mpr ?_
    intro σ J _ _ _ φ ψ
    rw [singletDefectAnomaly_ev g δ φ ψ hd hc hG hA hq hq' hs hs' hτ hL κ hκ, h1 I τ hτ φ ψ, map_zero]

end Master

end HTProof.Uniform
end
