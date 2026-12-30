module

public import HTProof.Uniform.MesonDefectAction
public import HTProof.Uniform.MesonSurfaces

/-!
# The effective action with a defect and mesons, by powers of `ħ`, words and mesons

Layer D, statement M3 of `SPEC.md`, section 8, for the pairs of uniform couplings with mesons of M6 and M9. For a
uniform coupling `g` of the bulk and `δ` on the defect, both with mesons, `mesonDefectActionPart g δ φ ψ L k b n l` is
the part `W^L_{k,b,n,l}(g, δ)(φ, ψ)` of the effective action: the coefficient of `ħ^k ∏ ν_a^(l_a)` in the sum over the
graphs with `b` new words without the type `f` and `n` mesons. The powers of `ħ` and `ν_a` in the coefficients of `g`
and `δ` are included. The parts of the left side of the master equation are `mesonDefectAnomalyPart g δ φ ψ L k b n l`.

* `mesonDefectAction_ev_parts`, `mesonDefectAnomaly_ev_parts`: for every even `ħ` the effective action of the theory of
  the matrix entries with its defect is the sum over `k`, `b`, `n` and `l` of
  `ħ^(k + b - 1 + [n > 0]) ∏ (ħ N_a)^(l_a)` times the parts.
* `mesonDefectRegulated_ev_parts`: this holds also with a cutoff, for presentations by products of mesons and closed
  words.
* `tendsto_mesonDefectActionPart`, `mesonDefectActionPart_small`: statement D2 for each part.
* `tendsto_mesonDefectAnomalyPart`, `mesonDefectAnomalyPart_variation`: statement D3 for each part.
* `mesonDefectEta_eq_zero_iff_parts`: statement D4 for all parts.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect.Intrinsic Graph TensorProduct Filter Topology
open Graph.Defect.Intrinsic (Diagram Series)
open Strings.Lines (Typed sizes)
open TestIntegral (bare)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι κ C I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ} {q : Types ι C} {q' : Types κ C}
  {R : Type} [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}
  {f : C} {τ : I → C} [Fintype I]

/-! ## The parts of the effective action -/

section Parts

variable (g : MesonSpace q f G P (h+r+(t+s))) (δ : MesonDefectSpace q q' f G A P)
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)

/-- **The part `W^L_{k,b,n,l}(g, δ)(φ, ψ)` of the effective action** of a theory with a defect: the coefficient of
`ħ^k ∏ ν_a^(l_a)`, for `b` new words without the type `f` and `n` mesons. -/
def mesonDefectActionPart (L : ℝ) (k b n : ℕ) (l : C →₀ ℕ) : Response σ R :=
  singletPart k b n l (mesonDefectAction g δ φ ψ L)

/-- **The part of the left side of the master equation** of a theory with a defect: the coefficient of
`ħ^k ∏ ν_a^(l_a)`, for `b` new words without the type `f` and `n` mesons. -/
def mesonDefectAnomalyPart (L : ℝ) (k b n : ℕ) (l : C →₀ ℕ) : Response σ R :=
  singletPart k b n l (mesonDefectAnomaly g δ φ ψ L)

variable (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A) (hτ : sizes τ f = 1)

section Values

include hq hq' hτ

/-- **M3 with a cutoff, for a theory with a defect and with mesons.** Let `F` and `F'` be families of products of mesons
and closed words without the type `f`. For every finite set of indices with one index of the type `f` and every even `ħ`
the regulated sum over the graphs in the theory of the matrix entries is the sum over the powers `k` of `ħ` and `l_a` of
the `ν_a` and the numbers `b` of new words without the type `f` and `n` of mesons of
`ħ^(k + b - 1 + [n > 0]) ∏ (ħ N_a)^(l_a)` times the parts of the sum for the words without indices, in which the mesons
at each vertex are joined to one closed word. -/
theorem mesonDefectRegulated_ev_parts {F : TraceFamily q (h+r) (Coeff C R)} (hF : F.Mesonic f)
    {F' : TraceFamily (defectTypes q q' r) h (Coeff C R)} (hF' : F'.Mesonic f) (P : Parameters R) (N : ℕ) (ε L : ℝ) :
    Finite.regulated φ ψ P.hbar (F.expandWith (Names.self G) (F.mesonCoeff f P (sizes τ)))
      (F'.expandWith (Names.defect G A) (F'.mesonCoeff f P (sizes τ))) N ε L =
        ∑ᶠ x : ℕ × ℕ × ℕ × (C →₀ ℕ), (LinearMap.mulLeft ℂ
          (mesonFactor P.hbar (sizes τ) x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor _ (singletPart x.1 x.2.1 x.2.2.1 x.2.2.2
            ((F.join f).mesonRegulated f (F'.join f) φ ψ N ε L)) := by
  rw [← hF.join_expand (Names.self G) hτ P, ← hF'.join_expand (Names.defect G A) hτ P,
    mesonDefectRegulated_ev φ ψ N hq hq' hτ P ε L]
  exact mesonTotal_eq_finsum P (sizes τ) (TraceFamily.mesonDefectSum_sorted φ ψ _ _ _ _ _)

include hd hc hG hA

variable {L : ℝ} (hL : 0 < L) (ħ : R) (he : P.parity ħ = ħ)
include hL

/-- **M3 for pairs with mesons: the values.** For every finite set of indices with one index of the type `f` and every
even `ħ` the effective action of the theory of the matrix entries with its defect is the sum over the powers `k` of `ħ`
and `l_a` of the `ν_a` and the numbers `b` of new words without the type `f` and `n` of mesons of
`ħ^(k + b - 1 + [n > 0]) ∏ (ħ N_a)^(l_a) W^L_{k,b,n,l}(g, δ)(φ, ψ)`. Only finitely many are not zero. -/
theorem mesonDefectAction_ev_parts : FiniteCoupling.action φ ψ (g.ev τ ħ he) (δ.ev τ ħ he) L =
    ∑ᶠ x : ℕ × ℕ × ℕ × (C →₀ ℕ), (LinearMap.mulLeft ℂ
      (mesonFactor ħ (sizes τ) x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor _
        (mesonDefectActionPart g δ φ ψ L x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [mesonDefectAction_ev g δ φ ψ hd hc hG hA hq hq' hτ hL ħ he]
  exact mesonTotal_eq_finsum (P.atLoop ħ he) (sizes τ) (mesonDefectAction_sorted g δ φ ψ L)

/-- The values of the left side of the master equation. -/
theorem mesonDefectAnomaly_ev_parts : FiniteCoupling.anomaly φ ψ (g.ev τ ħ he) (δ.ev τ ħ he) L =
    ∑ᶠ x : ℕ × ℕ × ℕ × (C →₀ ℕ), (LinearMap.mulLeft ℂ
      (mesonFactor ħ (sizes τ) x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor _
        (mesonDefectAnomalyPart g δ φ ψ L x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [mesonDefectAnomaly_ev g δ φ ψ hd hc hG hA hq hq' hτ hL ħ he]
  exact mesonTotal_eq_finsum (P.atLoop ħ he) (sizes τ) (mesonDefectAnomaly_sorted g δ φ ψ L)

end Values

/-! ## Statements D2 to D4 for each part -/

variable {L : ℝ} (hL : 0 < L) (k b n : ℕ) (l : C →₀ ℕ)

section Limits

variable {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
  (p : Response σ R →ₗ[ℂ] W)
include hd hc hG hA hq hq' hτ

section

variable {F : TraceFamily q (h+r) (Coeff C R)} (hF : F.Good G.odd P (fun _ => False) (h+r+(t+s)))
  (hg : toMesons q f (F.sum G.odd) = g.val) {F' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
  (hF' : F'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
  (hδ : toMesons (defectTypes q q' r) f (F'.sum (theory G.odd A r).odd) = δ.val) {N : ℕ} (hN : F.vertexBound P ≤ N)
include hF hg hF' hδ hN hL

/-- **D2 with a defect and mesons, for each part.** The parts of the regulated sums converge without counterterms. -/
theorem tendsto_mesonDefectActionPart :
    Tendsto (fun ε => p (singletPart k b n l (F.mesonRegulated f F' φ ψ N ε L))) (𝓝[>] 0)
      (𝓝 (p (mesonDefectActionPart g δ φ ψ L k b n l))) :=
  tendsto_mesonDefectAction g δ φ ψ hd hc hG hA hq hq' hτ hL hF hg hF' hδ hN (b + n, n)
    (p.comp ((Coeff.monomialPart (l.optionElim k)).lTensor _))

/-- The parts of the regulated left sides of the master equation converge. -/
theorem tendsto_mesonDefectAnomalyPart :
    Tendsto (fun ε => p (singletPart k b n l (F.mesonRegulatedAnomaly f F' φ ψ N ε L))) (𝓝[>] 0)
      (𝓝 (p (mesonDefectAnomalyPart g δ φ ψ L k b n l))) :=
  tendsto_mesonDefectAnomaly g δ φ ψ hd hc hG hA hq hq' hτ hL hF hg hF' hδ hN (b + n, n)
    (p.comp ((Coeff.monomialPart (l.optionElim k)).lTensor _))

end

/-- **D2 at small scales, with a defect and mesons.** For `L → 0` the part of the effective action with `m` words, among
them `n` mesons, tends to the integral of the terms of `g` with these numbers over the bulk plus that of the terms of
`δ` with these numbers over the defect. -/
theorem mesonDefectAction_small (x : ℕ × ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] (p : Response σ (Coeff C R) →ₗ[ℂ] V) :
    Tendsto (fun L => p (mesonDefectAction g δ φ ψ L x)) (𝓝[>] 0)
      (𝓝 (p (singletIntegral f (G.matrices q τ) (Names.self G) φ g.val x +
        singletIntegral f (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A)
          (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) δ.val x))) := by
  obtain ⟨F, hF, h1, hg⟩ := g.exists_family
  obtain ⟨F', hF', h1', hδ⟩ := δ.exists_family
  let N := (F.join f).vertexBound P
  have h2 := value_bare_mesons (Names.self G) φ hτ h1 (wickOrder (h+r+(t+s))) N
  have h3 := value_bare_mesons (G := theory G.odd A r) (F := theory (G.matrices q τ).odd (A.matrices q' τ) r)
    (Names.defect G A) (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) hτ h1' (wickOrder (h+t)) N
  rw [wickOrder_zero, one_smul, hg] at h2
  rw [wickOrder_zero, one_smul, hδ] at h3
  have h4 := IntegralSum.small ((F.join f).mesonExpansion f (Names.self G) φ (wickOrder (h+r+(t+s))) N x) p
    (Defect.dim_pos hc)
  have h5 := IntegralSum.small ((F'.join f).mesonExpansion (G := theory G.odd A r) f (Names.defect G A)
    (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) (wickOrder (h+t)) N x) p hd
  have h6 := Series.small ((F.join f).mesonMixedExpansion f G A (F'.join f) (ambientTest _ _ φ ψ)
    (wickOrientation h t r s) N x) p hc
  have h7 := (h4.add h5).add h6
  rw [add_zero] at h7
  simp only [← map_add] at h7
  rw [← h2, ← h3]
  refine Tendsto.congr' ?_ h7
  filter_upwards [self_mem_nhdsWithin] with L hL
  rw [mesonDefectAction_eq g δ φ ψ hd hc hG hA hq hq' hτ hL hF.join (h1.toMesons_join.trans hg) hF'.join
    (h1'.toMesons_join.trans hδ) (N := N) le_rfl]
  rfl

/-- **D2 at small scales, with a defect and mesons, for each part.** For `L → 0` the part tends to the integral of the
terms of `g` with `ħ^k ∏ ν_a^(l_a)`, `b` words without the type `f` and `n` mesons over the bulk plus that of the terms
of `δ` of this form over the defect. -/
theorem mesonDefectActionPart_small : Tendsto (fun L => p (mesonDefectActionPart g δ φ ψ L k b n l)) (𝓝[>] 0)
    (𝓝 (p (singletPart k b n l (singletIntegral f (G.matrices q τ) (Names.self G) φ g.val +
      singletIntegral f (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A)
        (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) δ.val)))) :=
  mesonDefectAction_small g δ φ ψ hd hc hG hA hq hq' hτ (b + n, n)
    (p.comp ((Coeff.monomialPart (l.optionElim k)).lTensor _))

end Limits

include hL

/-- **D3 with a defect and mesons, for each part.** The part of the left side of the master equation is minus the
coefficient of `θ` on the right in the same part of the effective action at
`(g + θ η^f_∞(g), δ + θ η^f_(Y,∞)(g, δ))`. -/
theorem mesonDefectAnomalyPart_variation (hτ : sizes τ f = 1) : mesonDefectAnomalyPart g δ φ ψ L k b n l =
    -(coeff P.parity).lTensor _ (mesonDefectActionPart (g.shift (mesonEta (Defect.dim_pos hc) hG hq g))
      (δ.shift (mesonDefectEta hd hc hA hq hq' g δ)) φ ψ L k b n l) := by
  refine (congrArg (singletPart k b n l)
    (mesonDefectAnomaly_variation hd hc hG hA hq hq' g δ φ ψ hL hτ)).trans ?_
  exact (map_neg (singletPart k b n l) _).trans (congrArg Neg.neg (singletPart_theta k b n l _))

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
/-- **D4 with a defect and mesons, for all parts.** Both vector fields are zero at `(g, δ)` if and only if all parts of
the left side of the master equation are zero, for all finite sets of indices with one index of the type `f` and all
test fields, at one scale `L > 0`. -/
theorem mesonDefectEta_eq_zero_iff_parts : mesonEta (Defect.dim_pos hc) hG hq g = 0 ∧
    mesonDefectEta hd hc hA hq hq' g δ = 0 ↔
      ∀ (I : Type) [Fintype I] (τ : I → C), sizes τ f = 1 → ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J]
        (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)
        (k b n : ℕ) (l : C →₀ ℕ), mesonDefectAnomalyPart g δ φ ψ L k b n l = 0 := by
  refine (mesonDefectEta_eq_zero_iff hd hc hG hA hq hq' g δ hL).trans (forall_congr' fun I =>
    ⟨fun h1 _ τ hτ σ J _ _ _ φ ψ k b n l => ?_, fun h1 => ?_⟩)
  · rw [mesonDefectAnomalyPart, h1 τ hτ φ ψ, map_zero]
  · intro _ τ hτ σ J _ _ _ φ ψ
    exact sortedMesons_eq_zero (mesonDefectAnomaly_sorted g δ φ ψ L) fun k b n l => h1 τ hτ φ ψ k b n l

end Parts

end HTProof.Uniform
end
