module

import HTProof.Examples.CubicOdd
import HTProof.Fields.Differential
import HTProof.Fields.HeatExistence

/-! Jacobi gives one zero of eta for both the differential and the heat-kernel action.
For every presentation of the coupling the regulated sums converge at each
positive scale and the regulated master equation tends to zero. -/

namespace HTProof.Pairing.Examples

open Operator Operator.PairingData IntegralSum TestIntegral Filter Topology

private def heatLimits {α R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ]
    [Fintype σ] [Fintype J] {H T : ℕ} (G : PairingData α H T) (P : Parameters R)
    (g : G.SpaceAt P (H + T)) (φ : TestField G.odd H T σ J) : Prop :=
  ∃ W : ℝ → Response σ R, ∀ p : Response σ R →ₗ[ℂ] ℂ,
    Tendsto (fun L => p (W L)) (𝓝[>] 0) (𝓝 (p ((G.integratedClass φ).rTensor R g.val))) ∧
    ∀ (X : G.Presentation P (H + T) g) (L : ℝ), 0 < L →
      Tendsto (fun ε => p (value (regulated ε L)
        (G.weightedExpansion φ P.hbar X.word X.parity X.coeff (wickOrder (H + T)) P.bound)))
        (𝓝[>] 0) (𝓝 (p (W L))) ∧
      Tendsto (fun ε => p (value (defect ε L)
        (G.weightedExpansion φ P.hbar X.word X.parity X.coeff (masterOrder (H + T)) P.bound)))
        (𝓝[>] 0) (𝓝 0)

example {α : Type} [Fintype α] {H T : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : LinearMap.BilinForm ℂ V} (b : Module.Basis α ℂ V) (ho : Odd (H + T))
    (hB : B.Nondegenerate) (hs : B.IsSymm) {m : V →ₗ[ℂ] V →ₗ[ℂ] V}
    (hm : ∀ x y, m y x = -m x y) (hi : ∀ x y z, B (m x y) z = B x (m y z))
    (hT : 2 ≤ T) (jac : ∀ x y z, m x (m y z) + m y (m z x) + m z (m x y) = 0)
    {R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
    (P : Parameters R) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r)
    (φ : TestField (CubicOdd.free ho hB b).odd H T σ J) :
    let G := CubicOdd.free ho hB b
    let F := CubicOdd.density H B b m
    ∃ h : G.Consistent F,
      let g := G.coupling P h.homogeneous hr he
      let Q := P.withLoop (PairingData.loopSign (H + T))
      G.eta h.pos h.compatible Q g = 0 ∧
      (G.differential h.pos h.compatible (P := Q) g)^2 = 0 ∧
      heatLimits G P g φ := by
  let G := CubicOdd.free ho hB b
  have h := (CubicOdd.cubicOdd_iff b ho hB hs hm hi hT).mpr jac
  let g := G.coupling P h.homogeneous hr he
  have hz := h.eta_loop P hr he (PairingData.loopSign (H + T))
  obtain ⟨W, hW⟩ := G.existence P h.compatible h.pos g hz φ
  exact ⟨h, hz, G.differential_sq h.pos h.compatible (P := P.withLoop _) g hz,
    W, fun p => ⟨(hW p).1, fun X => (hW p).2 X P.bound P.nil⟩⟩

end HTProof.Pairing.Examples
