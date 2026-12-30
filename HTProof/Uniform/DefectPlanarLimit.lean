module

public import HTProof.Uniform.DefectMaster
public import HTProof.Uniform.PlanarLimit

/-!
# The planar limit with a defect

Layer D, for statements M3 and M6 of `SPEC.md`, section 8. The setting is that of `PlanarLimit.lean`, for a uniform
coupling `g` of the bulk and a uniform coupling `δ` on a defect of positive dimension: there are `m_a + (N + 1) n_a`
indices of the type `a`, `m_a` of them form a block, `ħ = λ / (N + 1)`, and the test fields `φ` of the bulk and `ψ` of
the defect are zero for the entries outside the block. The effective action has a finite expansion in powers of
`1/(N + 1)`, and its limit is the part of the genus zero with one trace (`tends_defectAction`). The same holds for the
left side of the master equation (`tends_defectAnomaly`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Defect.Intrinsic Graph TensorProduct
open Strings.Lines (sizes)
open scoped Classical

variable {ι κ C I K σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ} {q : Types ι C} {q' : Types κ C}
  {R : Type} [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}
  {τ : I → C} [Fintype I] [Fintype K] (χ : K → C) (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P)
  (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)
  (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A) {L : ℝ} (hL : 0 < L) {lam : R} (hl : P.parity lam = lam)
include hd hc hG hA hq hq' hL

omit hG hA hq hq' in
/-- The effective action for test fields in a block. -/
theorem defectAction_inBlock (N : ℕ) :
    defectAction g δ (blockField (copies χ N) 1 φ) (blockField (copies χ N) 1 ψ) L = defectAction g δ φ ψ L := by
  rw [defectAction, TraceFamily.defectAction_block _ _ _ _ _ _ _ hd hc hL, scaleWords_one]
  rfl

omit hG hA hq hq' in
/-- The left side of the master equation for test fields in a block. -/
theorem defectAnomaly_inBlock (N : ℕ) :
    defectAnomaly g δ (blockField (copies χ N) 1 φ) (blockField (copies χ N) 1 ψ) L = defectAnomaly g δ φ ψ L := by
  rw [defectAnomaly, TraceFamily.defectAnomaly_block _ _ _ _ _ _ _ hd hc hL, scaleWords_one]
  rfl

/-- **The planar limit with a defect.** Let `ħ = lam / (N + 1)`, let there be `(N + 1) n_a + m_a` indices of the type
`a`, where `m_a` of them form a block, and let the test fields be zero outside the block. Then the effective action has
a finite expansion in powers of `1/(N + 1)`. The limit is its part of the genus zero with one trace, at
`λ_a = n_a lam`. -/
theorem tends_defectAction : Tends (fun N : ℕ => FiniteCoupling.action (blockField (copies χ (N + 1)) 1 φ)
    (blockField (copies χ (N + 1)) 1 ψ) (g.ev (growing τ χ (N + 1)) (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N))
      (δ.ev (growing τ χ (N + 1)) (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N)) L)
        (defectActionAt g δ φ ψ L (sizeTimes P (sizes χ) hl) 0 1) := by
  have h0 : defectAction g δ φ ψ L 0 = 0 := by
    rw [defectAction, TraceFamily.defectAction, TraceFamily.defectSum_zero]
  refine (tends_boundaryTotal P (sizes τ) (sizes χ) hl h0).congr fun N => ?_
  rw [defectAction_ev g δ _ _ hd hc hG hA hq hq' hL, defectAction_inBlock χ g δ φ ψ hd hc hL, sizes_growing]

/-- **The planar limit of the left side of the master equation with a defect.** -/
theorem tends_defectAnomaly : Tends (fun N : ℕ => FiniteCoupling.anomaly (blockField (copies χ (N + 1)) 1 φ)
    (blockField (copies χ (N + 1)) 1 ψ) (g.ev (growing τ χ (N + 1)) (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N))
      (δ.ev (growing τ χ (N + 1)) (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N)) L)
        (defectAnomalyAt g δ φ ψ L (sizeTimes P (sizes χ) hl) 0 1) := by
  have h0 : defectAnomaly g δ φ ψ L 0 = 0 := by
    rw [defectAnomaly, TraceFamily.defectAnomaly, TraceFamily.defectSum_zero]
  refine (tends_boundaryTotal P (sizes τ) (sizes χ) hl h0).congr fun N => ?_
  rw [defectAnomaly_ev g δ _ _ hd hc hG hA hq hq' hL, defectAnomaly_inBlock χ g δ φ ψ hd hc hL, sizes_growing]

end HTProof.Uniform
end
