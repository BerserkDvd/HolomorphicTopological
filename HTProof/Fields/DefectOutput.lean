module

public import HTProof.Fields.DefectIdentify
public import HTProof.Fields.DefectPhase

/-!
# The output of a matching as a term of the vector field

Layer F, for the statements F1 and D3 of `SPEC.md` with a defect (section 7). The output of a
matching (`output`) is a polynomial in the derivatives of the letters which are left over. It is
evaluated in the amplitude of a larger graph. Its class as an interaction is a term of the vector
field:

* `output_eta`: if a vertex is on the defect, the output gives the contribution `etaTerm` of the
  matching to the component of the vector field on the defect, with the sign `faceSign`. Here `pack`
  maps a polynomial to an interaction on the defect.
* `output_bracket`: if all vertices are in the bulk, the outputs of all matchings add up to the
  bracket `wordBracket` of the bulk theory.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {n m k h t r s : ℕ}

open Koszul Operator JetWord Pairing.Defect

variable {ι R : Type} [Ring R] [Algebra ℂ R] {l : ℕ} (G : PairingData ι (h+r) (t+s))
  (D : Finset (Fin (n+1))) (hc : 0 < r+s) {w : Fin l → Fin (n+1)}
  (a : Fin l → ι) (p : Matching w) (P : Jets (Fin l) (h+r))

/-- **The output of the matching `p`** of the letters `a i`: the contraction of its edges in the
polynomial `P`, with the pairings, their Koszul sign and the sign `faceSign`. Here `D` is the set of
the vertices on the defect. The output is zero if the matching is empty, its graph is not connected,
or no letter is left over. -/
def output : Jets (Fin (unused p).card) (h+r) :=
  if p.val.Nonempty ∧ (graph p).Connected ∧ (unused p).Nonempty then
    faceSign D h t r s • (wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
      insert D (graph p) (Function.Embedding.refl _) (freeOwner p) t hc (arrange p P))
  else 0

/-- Without a vertex on the defect the output is the polynomial of the bracket of the bulk
theory. -/
theorem output_bulk : output G ∅ hc a p P = G.outputPolynomial a p P := by
  rw [output,PairingData.outputPolynomial]
  by_cases he : p.val.Nonempty
  · have hm := Finset.card_pos.mpr he
    by_cases hf : (unused p).Nonempty
    · by_cases hl : (graph p).Laman (h+r) (t+s)
      · have hg := hl.connected (by omega) hm
        rw [ite_eq_left ⟨he,hg,hf⟩,ite_eq_left ⟨he,hl,hf⟩,insert_bulk _ _ hc _ hg hl hm,
          show faceSign ∅ h t r s (n := n+1) = 1 by simp [faceSign],one_smul,
          smul_comm _ (Pairing.diagonal _ _),smul_smul]
        rfl
      · simp [hl,insert_bulk_zero _ _ hc _ hl]
    · simp [hf]
  · simp [he]

/-- With a vertex on the defect the output is given by the polynomial `outputSymbol`. -/
theorem output_mixed (hd : D.Nonempty) (he : p.val.Nonempty)
    (hg : (graph p).Connected) (hf : (unused p).Nonempty) :
    output G D hc a p P =
      faceSign D h t r s • (wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
        ((vertexFactor h)⁻¹ • outputSymbol D hd (freeOwner p) (graph p) hg hc t
          (differences _ _ _ (arrange p P)))) := by
  rw [output,ite_eq_left ⟨he,hg,hf⟩,insert_mixed _ _ hc _ D hg hd]

/-- The interaction on the defect of a polynomial in the momenta of the bulk fields `a i`. This is
`realize` without the factor for the normalization of the volume. -/
def pack (odd : ι → Bool) (h t r : ℕ) (a : Fin l → ι) (hl : 0 < l) :
    Momenta l h r →ₗ[ℂ] Local odd h r :=
  vertexFactor h • realize odd h t r a hl

/-- The interaction `pack` of a monomial is the class of its word. -/
theorem pack_monomial (hl : 0 < l) (d : Fin l × Fin (h+r) →₀ ℕ) :
    pack G.odd h t r a hl (monomial d 1) =
      (Pairing.Defect.labels G.odd h t r).wordClass (packed a hl d) := by
  erw [pack,LinearMap.smul_apply,realize_monomial,smul_smul,mul_inv_cancel₀ (vertexFactor_ne h),
    one_smul]

variable (z : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (ℏ : R)

/-- **The interaction of the output is the contribution to the vector field on the defect**, with
the sign `faceSign`, if a vertex is on the defect and there are at least two vertices. -/
theorem output_eta (hd : D.Nonempty) (hn : 0 < n) (q : Matching (JetWord.owner z)) :
    (if hf : 0 < (unused q).card then
      pack G.odd h t r (JetWord.labels z ∘ freeLabel q) hf
        (output G D hc (JetWord.labels z) q (tensorJets (jets z))) ⊗ₜ[ℂ] G.matchWeight z u c ℏ q
    else 0) = faceSign D h t r s • etaTerm D hd hc G ℏ z u c q := by
  by_cases hf : 0 < (unused q).card
  · rw [dite_eq_left hf,etaTerm]
    by_cases hg : (graph q).Connected
    · have hm := Finset.card_le_univ (graph q).tree
      rw [(graph q).card_tree hg,Fintype.card_fin] at hm
      have he := Finset.card_pos.mp (hn.trans_le hm)
      rw [dite_eq_left ⟨hg,hf⟩,output_mixed _ _ _ _ _ _ hd he hg (Finset.card_pos.mp hf),
        map_smul,map_smul,pack,LinearMap.smul_apply,map_smul,smul_smul (vertexFactor h),
        mul_inv_cancel₀ (vertexFactor_ne h),one_smul,
        ← TensorProduct.smul_tmul',← TensorProduct.smul_tmul']
    · simp [hg,output]
  · simp [hf,etaTerm]

/-- **The outputs of all matchings add up to the bracket of the bulk theory**, if no vertex is on
the defect. -/
theorem output_bracket (hpos : 0 < h+r+(t+s)) :
    (∑ q : Matching (JetWord.owner z),
      G.realizeClass (JetWord.labels z ∘ freeLabel q)
        (jetClass _ _ (output G ∅ hc (JetWord.labels z) q (tensorJets (jets z)))) ⊗ₜ[ℂ]
      G.matchWeight z u c ℏ q) = G.wordBracket hpos z u c ℏ := by
  rw [PairingData.wordBracket,PairingData.gradedBracket_word]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [output_bulk,PairingData.gradedOutput,PairingData.loopOutput,LoopPolynomial.times_tmul,
    LinearMap.rTensor_tmul,PairingData.outputPolynomial_class]
  rfl

end HTProof.Pairing.Marked
end
