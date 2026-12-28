module

import HTProof.Fields.HeatExistence

/-! With a topological direction, a zero at the original loop parameter gives
a heat-kernel action whose small-scale limit recovers the interaction. -/

open HTProof HTProof.Pairing HTProof.Pairing.Operator Filter Topology

example {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
    {H T : ℕ} (G : PairingData ι H T) (P : Parameters R) (hG : G.fields.Compatible)
    (hT : 1 ≤ T) (hd : 0 < H + T) (g : G.SpaceAt P (H + T))
    (hg : G.eta hd hG P g = 0) (φ : TestField G.odd H T σ J) :
    ∃ W : ℝ → Response σ R, ∀ p : Response σ R →ₗ[ℂ] ℂ,
      Tendsto (fun L => p (W L)) (𝓝[>] 0) (𝓝 (p ((G.integratedClass φ).rTensor R g.val))) := by
  have h : G.eta hd hG (P.withLoop (PairingData.loopSign (H + T))) g = 0 := by
    apply Subtype.ext
    rw [G.eta_loopSign hT hd hG P g, hg]
  obtain ⟨W, hW⟩ := G.existence P hG hd g h φ
  exact ⟨W, fun p => (hW p).1⟩
