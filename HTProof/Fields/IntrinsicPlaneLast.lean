module

public import HTProof.Fields.IntrinsicPlaneAmplitude
public import HTProof.Fields.IntrinsicResidual

/-!
# The last word in sums over matchings with all vertices on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. Let all vertices be on the defect. The sum over
the matchings, as a function `last` of the word at the last vertex, is the sum of the theory on the
defect in which this word is at any of the vertices, averaged over its position with the signs for
moving it (`slotAverage`, `plane_last`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 205000
open Operator JetWord Koszul TensorProduct Graph Graph.Defect MvPolynomial Marked
open Graph.Defect.Intrinsic (restrictForm includePlane planeTest extendIndex graphValue_plane planeValue)
variable {ι κ σ J : Type} [LinearOrder σ] {odd : ι → Bool} {h t r s k n m : ℕ}
variable [Fintype σ] [Fintype J] (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  {R : Type} [Ring R] [Algebra ℂ R] {l : ℕ} (ℏ : R) (L : ℝ) (hc : 0 < r+s)
  (b : R) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (ht : 0 < h+t)
  (x : Fin (n+1) → JetWord (Label ι κ r) h) (y : JetWord (Label ι κ r) h)

/-- The letters of the words `z` on the defect, written as fields of the bulk and of the defect, are
those of the words `defectWord (z i)`. -/
theorem plane_reads (z : Fin (n+1) → JetWord (Label ι κ r) h) (i : Fin (n+1)) :
    Reads (JetWord.owner z) (Prod.fst ∘ asJet ∘ JetWord.labels z)
      (fun j => rename (Fin.castAdd r) (jets z j) *
        normalMonomial h (asJet (JetWord.labels z j))) i (defectWord (z i)) := by
  obtain ⟨f,hf,ho,ha,hu,hs⟩ := reads_owner z i
  refine ⟨f,hf,ho,fun j : Fin (z i).len => ?_,fun j : Fin (z i).len => ?_,hs⟩
  · simp only [Function.comp_apply,ha]
    rfl
  · dsimp only
    rw [ha,hu]
    rfl

include hc hG hA ht in
/-- **The sum over the matchings with the word `y` at the last vertex**, for the words `x` at the
other vertices, all on the defect, is the average `slotAverage` of the theory on the defect. The
propagators are assumed to be graded symmetric. -/
theorem plane_last :
    last G A (ambientTest G A φ ψ) ℏ L Finset.univ (defectWord ∘ x) (fun _ => b)
        (defectWord y).label (tensorJets (defectWord y).jet) =
      (theory G.odd A r).slotAverage (test G.odd A φ ψ) ℏ L x y b := by
  let z := finalWord x y
  have hr := plane_reads z
  have hz : defectWord ∘ z = finalWord (defectWord ∘ x) (defectWord y) := by
    rw [show z = finalWord x y from rfl,final_comp]
  change ∀ i, Reads _ _ _ i ((defectWord ∘ z) i) at hr
  rw [hz] at hr
  rw [PairingData.slotAverage_eq _ _ _ _ _ (compatible G.odd A hA r) ht,
    ← PairingData.letterAmplitude_words _ _ _ _ _ _ (compatible G.odd A hA r) ht _ _ _ (reads_owner z),
    ← Transfer.plane_amplitude G A φ ψ ℏ L hc b,Marked.lift_tensor]
  exact (amplitude_last G A _ ℏ L Finset.univ (defectWord ∘ x) hG hA ht b (defectWord y)
    _ _ _ hr).symm

end HTProof.Pairing.Defect.Intrinsic.Volume
end
