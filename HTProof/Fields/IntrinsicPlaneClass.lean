module

public import HTProof.Fields.IntrinsicPlaneOutput

/-!
# Autonomous output in the defect slot of a two-species amplitude
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 186000
open Graph Graph.Defect Operator JetWord TensorProduct Koszul MvPolynomial
variable {n m h t r s k l : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))
  (x : Fin n → JetWord (ι ⊕ κ) (h+r)) (b : ℕ → R) (a : Fin l → ι ⊕ κ)
open LoopPolynomial
variable (ht : 0 < h+t) (hc : 0 < r+s) (hL : 0 < L) (hn : 0 < n) (hd : D.Nonempty)

theorem defectMap_class (z : Fin l → Label ι κ r) (hl : 0 < l) (P : Jets (Fin l) h) :
    defectMap G A φ ℏ L D x b ht hc hL hn hd
      ((theory G.odd A r).realizeClass z (jetClass _ _ P)) =
      last G A φ ℏ L D x b (Prod.fst ∘ asJet ∘ z) (Marked.liftJets h (asJet ∘ z) P) := by
  rw [← separate_sum P,map_sum,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul,map_smul,map_smul,map_smul,map_smul,Marked.lift_tensor]
  exact congrArg (P.coeff m.val • ·) (defectMap_word G A φ ℏ L D x b ht hc hL hn hd
    ⟨l,hl,z,Pairing.separate m.val⟩)

variable (y : Fin (k+1) → JetWord (Label ι κ r) h)
  (u : Fin (k+1) → ℕ) (v : Fin (k+1) → R)

include ht in
theorem plane_bracket :
    (∑ q : Matching (JetWord.owner y),
      (theory G.odd A r).realizeClass (JetWord.labels y ∘ freeLabel q)
        (jetClass _ _ ((theory G.odd A r).outputPolynomial (JetWord.labels y) q
          (tensorJets (jets y)))) ⊗ₜ[ℂ] (theory G.odd A r).matchWeight y u v ℏ q) =
      (theory G.odd A r).wordBracket ht y u v ℏ := by
  rw [PairingData.wordBracket,PairingData.gradedBracket_word]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [PairingData.gradedOutput,PairingData.loopOutput,LoopPolynomial.times_tmul,
    LinearMap.rTensor_tmul,PairingData.outputPolynomial_class]
  rfl

theorem plane_jets :
    tensorJets (jets (defectWord ∘ y)) =
      Marked.liftJets h (asJet ∘ JetWord.labels y) (tensorJets (jets y)) := by
  rw [Marked.lift_tensor]
  rfl

theorem last_output (z : Fin l → Label ι κ r) {w : Fin l → Fin (k+1)}
    (q : Matching w) (P : Jets (Fin l) h) :
    defectMap G A φ ℏ L D x b ht hc hL hn hd
      ((theory G.odd A r).realizeClass (z ∘ freeLabel q)
        (jetClass _ _ ((theory G.odd A r).outputPolynomial z q P))) =
    last G A φ ℏ L D x b ((Prod.fst ∘ asJet ∘ z) ∘ freeLabel q)
      (output G A Finset.univ hc (Prod.fst ∘ asJet ∘ z) q
        (Marked.liftJets h (asJet ∘ z) P)) := by
  rw [Transfer.plane_output G A z q hc ht]
  by_cases hf : 0 < (unused q).card
  · exact defectMap_class G A φ ℏ L D x b ht hc hL hn hd _ hf _
  · have hz := mt Finset.card_pos.mpr hf
    simp [PairingData.outputPolynomial,hz]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
