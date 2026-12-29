module

public import HTProof.Fields.IntrinsicLastMap
public import HTProof.Fields.IntrinsicPlaneOutput

/-!
# Matchings with all vertices on the defect and the bracket of the theory on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. For fixed words at the other vertices the sum
over the matchings of all letters at the scale `L` is a function `last` of the word at the last
vertex. If this vertex is on the defect and `L > 0`, it defines a linear function `defectMap` on the
interactions on the defect. This file evaluates it at the results of matchings with all vertices on
the defect.

* `plane_bracket`: the bracket of words in the theory on the defect is a sum over the matchings of
  their letters. Each matching contributes one interaction.
* `last_output`: the value of `defectMap` at this interaction is the value of `last` at the result
  `output` of the same matching, when the letters are regarded as fields of the bulk and of the
  defect.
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

/-- The value of `defectMap` at the interaction of a polynomial `P` in the derivatives of the
letters `z` on the defect. -/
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
/-- **The bracket of the theory on the defect** for the words `y` with the coefficients `v` is the
sum over the matchings of their letters. -/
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

/-- The derivatives of the letters of words on the defect, in the fields of the bulk and of the
defect. -/
theorem plane_jets :
    tensorJets (jets (defectWord ∘ y)) =
      Marked.liftJets h (asJet ∘ JetWord.labels y) (tensorJets (jets y)) := by
  rw [Marked.lift_tensor]
  rfl

/-- **The insertion of the result of a matching** `q` with all vertices on the defect at the last
vertex is the value of `defectMap` at the interaction which `q` gives in the theory on the
defect. -/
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
