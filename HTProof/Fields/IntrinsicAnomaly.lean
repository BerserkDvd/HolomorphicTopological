module

public import HTProof.Universal.IntrinsicFlux
public import HTProof.Fields.IntrinsicExpansion

/-!
# Existence of the BRST variation on presentations

Section 7, D3 (limit). The mixed part is the signed upper heat
flux minus the kinetic differential. Each has a limit separately.
Identification with the derivative along a coupled vector field is
a further statement.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct Koszul
open scoped Classical
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
open Filter Topology
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ : Orientation)

def regulatedAnomaly (b : ℕ) (ε L : ℝ) : Response σ R :=
  G.regulatedDefect φ P.hbar B.word B.parity B.coeff b ε L +
    (theory G.odd A r).regulatedDefect (test G.odd A φ ψ) P.hbar Y.word Y.parity Y.coeff b ε L +
    (expansion φ ψ B Y χ b).anomalyAt ε L

def anomaly (hg : G.fields.Compatible) (ha : A.fields.Compatible)
    (ht : 0 < h+t) (hr : 0 < r+s) (L : ℝ) : Response σ R :=
  G.quantumDefect φ P g hg (Nat.lt_of_lt_of_le hr (by omega)) L +
    (theory G.odd A r).quantumDefect (test G.odd A φ ψ) P δ (compatible G.odd A ha r) ht L +
    (expansion φ ψ B Y χ P.bound).anomaly L

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)

theorem anomaly_limit {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)
    {b : ℕ} (hb : P.ideal^b = ⊥) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (regulatedAnomaly φ ψ B Y χ b ε L)) (𝓝[>] 0)
      (𝓝 (p (anomaly φ ψ B Y χ hG hA hd hc L))) := by
  have hbulk := G.tendsto_quantumDefect φ P g hG (by omega) L hL B.word B.parity B.coeff
    B.degree_eq B.mem B.homogeneous B.presents hb p
  have hdef := (theory G.odd A r).tendsto_quantumDefect (test G.odd A φ ψ) P δ
    (compatible G.odd A hA r) hd L hL Y.word Y.parity Y.coeff Y.degree_eq Y.mem
      Y.homogeneous Y.presents hb p
  simp only [regulatedAnomaly,anomaly,map_add,independent φ ψ B Y χ hb P.nil]
  exact (hbulk.add hdef).add ((expansion φ ψ B Y χ P.bound).anomaly_limit p hc hL)

end HTProof.Pairing.Defect.Intrinsic
end
