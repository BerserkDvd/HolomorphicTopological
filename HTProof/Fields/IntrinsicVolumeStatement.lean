module

public import HTProof.Fields.IntrinsicVolumePhase

/-!
# Independence of the action of the presentation: the statement

Layer F, section 7 of `SPEC.md`. The sum over the graphs with both kinds of vertices depends only on
the couplings in the bulk and on the defect.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Graph Filter Topology
open scoped Classical

set_option maxHeartbeats 500000

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)}
  {A : PairingData κ h t} {P : Parameters R} (g : G.SpaceAt P (h+r+(t+s)))
  (δ : Coupling G.odd A P r)

/-- The mixed term of the effective action depends only on the couplings. This is proved in
`IntrinsicVolumeDescent.lean`. -/
def MixedVolumeDescends : Prop :=
  ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
    (B B' : Presentation G P (h+r+(t+s)) g)
    (Y Y' : Presentation (theory G.odd A r) P (h+t) δ) (L : ℝ), 0 < L →
    (expansion φ ψ B Y (volumeOrientation h t r s) P.bound).effective L =
      (expansion φ ψ B' Y' (volumeOrientation h t r s) P.bound).effective L

end HTProof.Pairing.Defect.Intrinsic

end
