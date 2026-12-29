module

public import HTProof.Fields.FiniteCouplingConsistency

/-!
# The existence theorem for couplings on a defect which need not be small

Layer D, for statement D12 of `SPEC.md`, section 7. The bulk is `ℂ^(h+r) × ℝ^(t+s)` and the defect
`ℂ^h × ℝ^t`, with `h+t > 0` and `r+s > 0`. The bulk coupling `g` is small: its coefficients are in
the nilpotent ideal of the parameters. The coupling `δ` on the defect is a sum of words with
coefficients, and only the coefficients of the words with a letter of the fields on the defect have
to be small.

* `FiniteCoupling.isTheory_iff`, the existence theorem: the two couplings define a perturbative
  theory (`FiniteCoupling.IsTheory`) if and only if they are a zero of the vector field. Every zero
  gives an effective action at each scale, the limit of the regulated sums without counterterms,
  which solves the master equation. At small scales it tends to the integral of the couplings
  (`FiniteCoupling.action_small`).
* `FiniteCoupling.isTheory_ofSmall`: for small couplings on the defect the definition agrees with
  the one of statement D8 (`Intrinsic.IsTheory`).

The anomaly at one scale already detects both equations (`FiniteCoupling.consistency`). As in
statement D8 the master equation is meant as a statement about sums over graphs
(`IntrinsicWickExistence.lean`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.FiniteCoupling

open Operator TensorProduct Koszul Operator.PairingData
open Filter Topology
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ}
  [Ring R] [Algebra ℂ R] {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P)

include hd hc in
/-- **D2.** At small scales the action tends to the integral of the two couplings. -/
theorem action_small {M : Type} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul ℂ M] (p : Response σ R →ₗ[ℂ] M) :
    Tendsto (fun L => p (action φ ψ g δ L)) (𝓝[>] 0)
      (𝓝 (p ((G.integratedClass φ).rTensor R g.val +
        (integral G.odd A φ ψ).rTensor R δ.val))) := by
  let B := Classical.choice (presentation_exists G P _ g)
  have h1 := Finite.action_small φ ψ P.hbar (.ofPresentation B) δ.prop.choose p
    (Finite.vertexBound P (.ofPresentation B)) hd hc
  rwa [δ.prop.choose_spec.value_eq, show (Family.ofPresentation B).value G = g.val from B.presents]
    at h1

/-- **The two couplings define a perturbative theory**: on all test fields there is one effective
action `W L` for each scale `L > 0`, which tends to the integral of the couplings as `L → 0`. For
every presentation of the couplings it is the limit of the regulated sums over the connected graphs
with fewer than `N` vertices, if `N` is large enough, with the signs of Wick's theorem and without
counterterms, and the left side of the regulated master equation tends to zero. -/
def IsTheory : Prop :=
  ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J),
    ∃ W : ℝ → Response σ R,
      (∀ {M : Type} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
        [ContinuousSMul ℂ M] (p : Response σ R →ₗ[ℂ] M),
        Tendsto (fun L => p (W L)) (𝓝[>] 0) (𝓝 (p ((G.integratedClass φ).rTensor R g.val +
          (integral G.odd A φ ψ).rTensor R δ.val)))) ∧
      ∀ (B : Presentation G P (h+r+(t+s)) g) (y : Family (Label ι κ r) h R),
        Presents G A P y δ.val → ∃ N₀, ∀ N ≥ N₀, ∀ L : ℝ, 0 < L →
        ∀ {M : Type} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
          [ContinuousSMul ℂ M] (p : Response σ R →ₗ[ℂ] M),
          Tendsto (fun ε => p (Finite.regulated φ ψ P.hbar (.ofPresentation B) y N ε L)) (𝓝[>] 0)
            (𝓝 (p (W L))) ∧
          Tendsto (fun ε => p (Finite.regulatedAnomaly φ ψ P.hbar (.ofPresentation B) y N ε L))
            (𝓝[>] 0) (𝓝 0)

omit [LinearOrder σ] [Fintype σ] [Fintype J]

variable {g δ}

include hA in
/-- **The existence theorem for couplings on a defect which need not be small.** The bulk coupling
`g` and the coupling `δ` on the defect define a perturbative theory if and only if they are a zero
of the vector field. -/
theorem isTheory_iff : IsTheory g δ ↔
    bulkEta hG (dim_pos hc) g = 0 ∧ eta hd hc g δ = 0 := by
  constructor
  · intro h0
    obtain ⟨B⟩ := presentation_exists G P _ g
    obtain ⟨y, hy⟩ := δ.prop
    refine (consistency hG hA hd hc B hy le_rfl one_pos).mp fun φ ψ => ?_
    obtain ⟨W, -, hW⟩ := h0 φ ψ
    obtain ⟨N, hN⟩ := hW B y hy
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun p => ?_
    rw [← Finite.anomaly_stable φ ψ P.hbar (Family.small_presentation B) hy.small le_rfl
      (le_max_right N _) hc one_pos]
    exact tendsto_nhds_unique (Finite.tendsto_regulatedAnomaly φ ψ P.hbar _ y p _ hd hc one_pos)
      (hN _ (le_max_left _ _) 1 one_pos p).2
  · intro h0 σ J _ _ _ φ ψ
    refine ⟨action φ ψ g δ, fun p => action_small hd hc φ ψ g δ p, fun B y hy =>
      ⟨Finite.vertexBound P (.ofPresentation B), fun N hN L hL => fun p => ⟨?_, ?_⟩⟩⟩
    · rw [action_eq hG hA hd hc φ ψ B hy hN hL]
      exact Finite.tendsto_regulated φ ψ P.hbar _ y p N hd hc hL
    · have h1 := Finite.tendsto_regulatedAnomaly φ ψ P.hbar (.ofPresentation B) y p N hd hc hL
      rwa [(consistency hG hA hd hc B hy hN hL).mpr h0 φ ψ, map_zero] at h1

variable (g) in
include hG hA hd hc in
/-- **For small couplings on the defect** the definition agrees with the one of statement D8. -/
theorem isTheory_ofSmall (δ : Coupling G.odd A P r) :
    IsTheory g (.ofSmall δ) ↔ Intrinsic.IsTheory g δ := by
  rw [isTheory_iff hG hA hd hc, Intrinsic.isTheory_iff hG hA hd hc, eta_ofSmall hA hd hc g δ]

end HTProof.Pairing.Defect.Intrinsic.FiniteCoupling
end
