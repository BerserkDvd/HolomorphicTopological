module

public import HTProof.Fields.DefectIdentify

/-!
# Matching the inserted jet to the local Maurer–Cartan operators

Section 7, F1 and D3. Keep an actual polynomial until the exterior
amplitude is evaluated. Its image in the appropriate local quotient
is the original bracket or the signed defect equation.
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

def output : Jets (Fin (unused p).card) (h+r) :=
  if p.val.Nonempty ∧ (graph p).Connected ∧ (unused p).Nonempty then
    faceSign D h t r s • (wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
      insert D (graph p) (Function.Embedding.refl _) (freeOwner p) t hc (arrange p P))
  else 0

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

theorem output_mixed (hd : D.Nonempty) (he : p.val.Nonempty)
    (hg : (graph p).Connected) (hf : (unused p).Nonempty) :
    output G D hc a p P =
      faceSign D h t r s • (wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
        ((vertexFactor h)⁻¹ • outputSymbol D hd (freeOwner p) (graph p) hg hc t
          (differences _ _ _ (arrange p P)))) := by
  rw [output,ite_eq_left ⟨he,hg,hf⟩,insert_mixed _ _ hc _ D hg hd]

def pack (odd : ι → Bool) (h t r : ℕ) (a : Fin l → ι) (hl : 0 < l) :
    Momenta l h r →ₗ[ℂ] Local odd h r :=
  vertexFactor h • realize odd h t r a hl

theorem pack_monomial (hl : 0 < l) (d : Fin l × Fin (h+r) →₀ ℕ) :
    pack G.odd h t r a hl (monomial d 1) =
      (Pairing.Defect.labels G.odd h t r).wordClass (packed a hl d) := by
  erw [pack,LinearMap.smul_apply,realize_monomial,smul_smul,mul_inv_cancel₀ (vertexFactor_ne h),
    one_smul]

variable (z : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (ℏ : R)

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
