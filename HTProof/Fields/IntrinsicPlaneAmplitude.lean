module

public import HTProof.Fields.IntrinsicPlaneExterior
public import HTProof.Fields.IntrinsicPlaneNormals
public import HTProof.Fields.IntrinsicPurePhase
public import HTProof.Fields.IntrinsicVolumeAmplitude

/-!
# The sum over the matchings with all vertices on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. Let letters on the defect be at vertices which
are all on the defect. Then the sum over the matchings at the scale `L` (`Volume.amplitude`) is that
of the theory on the defect (`letterAmplitude`), for the test field `test` which belongs to `φ` and
`ψ` (`plane_amplitude`). The two sums agree for each matching (`plane_matching`). A matching with an
edge which is not a defect edge contributes zero to both.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 210000
open Operator JetWord Koszul TensorProduct Graph Graph.Defect MvPolynomial Marked
open Graph.Defect.Intrinsic (restrictForm includePlane planeTest extendIndex graphValue_plane planeValue)
variable {ι κ σ J : Type} [LinearOrder σ] {odd : ι → Bool} {h t r s k n m : ℕ}
variable [Fintype σ] [Fintype J] (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  {R : Type} [Ring R] [Algebra ℂ R] {l : ℕ} (ℏ : R) (L : ℝ) (hc : 0 < r+s)
  (b : R) {w : Fin l → Fin (n+1)} (a : Fin l → Label ι κ r)

include hc

/-- The contribution of a matching is the same in the theory with the bulk and in the theory on the
defect, if all vertices are on the defect. -/
theorem plane_matching (p : Matching w) (U : Jets (Fin l) h) :
    Volume.matching G A (ambientTest G A φ ψ) ℏ L Finset.univ b (Prod.fst ∘ asJet ∘ a) p
        (liftJets h (asJet ∘ a) U) =
      (theory G.odd A r).matchingAmplitude (test G.odd A φ ψ) ℏ a L b p U := by
  rw [Volume.matching_eq,PairingData.matchingAmplitude_eq]
  split
  · rename_i hs
    by_cases he : colors Finset.univ w (Prod.fst ∘ asJet ∘ a) p = Finset.univ
    · rw [he,plane_wick G A a p he,intrinsic_sign (by decide),one_mul]
      by_cases hw : wickFactor (oddPlaces (theory G.odd A r).odd a)
          ((theory G.odd A r).fields.coeff a) p = 0
      · rw [hw,zero_smul,zero_smul]
      rw [arrange_lift G A a p hw]
      exact congrArg (fun u => _ • (u ⊗ₜ[ℂ] (ℏ ^ loops (n+1) p.val.card * b)))
        (plane_exterior G A φ ψ (a ∘ freeLabel p) (freeOwner p) (graph p) L hc hs.2 (arrange p U))
    · have hw : wickFactor (oddPlaces (theory G.odd A r).odd a)
          ((theory G.odd A r).fields.coeff a) p = 0 :=
        Classical.byContradiction fun h => he (plane_colors G A a p h)
      rw [hw,unsupported_exterior _ _ _ _ _ _ hc hs.2 he,zero_smul,TensorProduct.zero_tmul,smul_zero]
  · rfl

/-- **The sum over the matchings with all vertices on the defect** is that of the theory on the
defect. -/
theorem plane_amplitude (v : Fin l → Fin (n+1)) (U : Jets (Fin l) h) :
    Volume.amplitude G A (ambientTest G A φ ψ) ℏ L Finset.univ b v (Prod.fst ∘ asJet ∘ a)
        (liftJets h (asJet ∘ a) U) =
      (theory G.odd A r).letterAmplitude (test G.odd A φ ψ) ℏ L b v a U := by
  rw [Volume.amplitude,PairingData.letterAmplitude,LinearMap.sum_apply,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun p _ => plane_matching G A φ ψ ℏ L hc b a p U

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
