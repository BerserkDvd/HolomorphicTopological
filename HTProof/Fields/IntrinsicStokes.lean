module

public import HTProof.Fields.IntrinsicAnomaly
public import HTProof.Universal.IntrinsicStokes

/-!
# Stokes' theorem for the sums over graphs of a theory with a defect

Layer F, for statement D8 of `SPEC.md`, section 7. With a cut-off `ε` the anomaly is the sum of the
upper faces `t_e = L` of the box `[ε, L]^m` of the times and of the kinetic terms. By the theorem of
Stokes this is the sum of the lower faces `t_e = ε` (`lower`, `stokes`). The sums run over the
graphs with bulk vertices only, with defect vertices only, and with both. For `ε → 0` the lower
faces tend to the anomaly at the scale `L` without cut-off (`lower_limit`).

The sums contain the graphs with fewer than `b` vertices. If the power `b` of the ideal of the
parameters is zero, the limit does not depend on `b`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct Koszul
open scoped Classical
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
open Filter Topology Graph
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ : Orientation)

/-- The sum of the lower faces `t_e = ε` over all graphs with fewer than `b` vertices: those with
bulk vertices only, with defect vertices only, and with both. The other times run from `ε` to
`L`. -/
def lower (b : ℕ) (ε L : ℝ) : Response σ R :=
  IntegralSum.value (TestIntegral.lower ε L) (G.expansion φ P.hbar B.word B.parity B.coeff b) +
    IntegralSum.value (TestIntegral.lower ε L) ((theory G.odd A r).expansion
      (test G.odd A φ ψ) P.hbar Y.word Y.parity Y.coeff b) +
    (expansion φ ψ B Y χ b).lower ε L

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)

include hc in
/-- **Stokes' theorem**: the anomaly with the cut-off `ε` is the sum of the lower faces. -/
theorem stokes (b : ℕ) {ε L : ℝ} (hε : 0 < ε) (hle : ε ≤ L) :
    regulatedAnomaly φ ψ B Y χ b ε L = lower φ ψ B Y χ b ε L := by
  rw [regulatedAnomaly,G.regulatedDefect_eq _ _ _ _ _ _ hε hle,
    (theory G.odd A r).regulatedDefect_eq _ _ _ _ _ _ hε hle,
    Graph.Defect.Intrinsic.Series.stokes _ hc hε hle]
  rfl

/-- The sum of the lower faces tends to the anomaly at the scale `L` for `ε → 0`. -/
theorem lower_limit {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)
    {b : ℕ} (hb : P.ideal^b = ⊥) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (lower φ ψ B Y χ b ε L)) (𝓝[>] 0)
      (𝓝 (p (anomaly φ ψ B Y χ hG hA hd hc L))) := by
  refine (anomaly_limit φ ψ B Y χ hG hA hd hc p hb hL).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hL] with ε hε
  exact congrArg p (stokes φ ψ B Y χ hc b hε.1 hε.2)

end HTProof.Pairing.Defect.Intrinsic
end
