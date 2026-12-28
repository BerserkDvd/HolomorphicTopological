module

public import HTProof.Fields.EffectiveLimit

/-!
# Ward identity for the connected expansion

Layer D, statement D3. The regulated defect is the upper boundary
minus the signed amplitude of the differential. After summing the
connected pairings it still equals the lower boundary, with limit
the sum of signed insertions. At small scales only the whole-graph
diagonals remain. `PairingData.ward` in `WardIdentity.lean` identifies
the insertion sum with the derivative of the effective functional along eta.
The sums here are without the signs `χ` and `χ'` of `SPEC.md`, section 4.3.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open IntegralSum TestIntegral Filter Topology
open scoped Classical

variable {ι R σ J β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ]
  [Fintype J] [Fintype β] {H T : ℕ}
  (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (b : ℕ)

def regulatedDefect (ε L : ℝ) : Response σ R :=
  value (defect ε L) (G.expansion φ h X v c b)

def effectiveDefect (L : ℝ) : Response σ R :=
  value (insertion L) (G.expansion φ h X v c b)

def diagonalDefect : Response σ R :=
  value TestIntegral.diagonal (G.expansion φ h X v c b)

theorem regulatedDefect_eq {ε L : ℝ} (hε : 0 < ε) (hL : ε ≤ L) :
    G.regulatedDefect φ h X v c b ε L = value (lower ε L) (G.expansion φ h X v c b) :=
  (G.expansion φ h X v c b).stokes hε hL

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)
  (hd : 0 < H+T)
include hd

theorem tendsto_regulatedDefect {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (G.regulatedDefect φ h X v c b ε L)) (𝓝[>] 0)
      (𝓝 (p (G.effectiveDefect φ h X v c b L))) :=
  (G.expansion φ h X v c b).ward p hd hL

theorem tendsto_effectiveDefect :
    Tendsto (fun L => p (G.effectiveDefect φ h X v c b L)) (𝓝[>] 0)
      (𝓝 (p (G.diagonalDefect φ h X v c b))) :=
  (G.expansion φ h X v c b).ward_small p hd

theorem diagonalDefect_zero_of_all
    (hz : ∀ L : ℝ, 0 < L → G.effectiveDefect φ h X v c b L = 0) :
    G.diagonalDefect φ h X v c b = 0 := by
  apply (Module.Free.chooseBasis ℂ (Response σ R)).eval_injective
  apply LinearMap.ext
  intro f
  change f (G.diagonalDefect φ h X v c b) = f 0
  refine tendsto_nhds_unique (G.tendsto_effectiveDefect φ h X v c b f hd) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  rw [hz L hL]

end HTProof.Pairing.Operator.PairingData
end
