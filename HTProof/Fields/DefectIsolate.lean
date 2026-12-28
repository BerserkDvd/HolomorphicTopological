module

public import HTProof.Fields.DefectResidual

/-!
# Isolating the interior tuple

Section 7, D3. Express the matching sum over a proper cluster in terms
of its inner and outer words, retaining the signs and the two ordered
products of parameters.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}

open Koszul Operator JetWord Pairing.Defect LoopPolynomial

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {l : ℕ} (G : PairingData ι (h+r) (t+s)) (φ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (L : Λ) (D : Finset (Fin (n+1))) (x : Fin n → JetWord ι (h+r))
  (b : ℕ → R)
  (hc : 0 < r+s)

def full (E : Finset (Fin (k+1))) (w : Fin l → Fin (k+1))
    (a : Fin l → ι) (v : Fin l → MvPolynomial (Fin (h+r)) ℂ) : Response σ R :=
  ∑ q : Matching w, last G φ ℏ L D x (fun _ => b q.val.card)
    (a ∘ freeLabel q) (output G E hc a q (tensorJets v))

variable (z : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
  (B : Finset (Fin (n+1))) (hi : B.card = k+1)

def slice : Response σ R :=
  let y := z ∘ B.orderEmbOfFin hi
  volumeSign (outerMarks D B) h t r s •
    (exteriorCrossing B u (rootDegree D B h t r s) •
      full G φ ℏ L (outerMarks D B) (z ∘ Bᶜ.orderEmbOfFin rfl) (G.blockCoeff ℏ z u c B)
        hc (resize hi (innerMarks D B)) (JetWord.owner y) (JetWord.labels y) (jets y))

theorem isolate (hG : G.fields.Compatible) (ho : 0 < Bᶜ.card) :
    survivingBlock (w := JetWord.owner z) D B hc φ (JetWord.labels z)
      (oddPlaces G.odd (JetWord.labels z)) (G.fields.coeff (JetWord.labels z))
      u c ℏ (tensorJets (jets z)) L =
    slice G φ ℏ L D hc z u c B hi := by
  have he := reads_unique (sectionOwner (JetWord.owner z) hi) _ _ (z ∘ B.orderEmbOfFin hi)
    (section_mono _ hi (monotone_owner z)) (fun i => reads_section hi i (reads_owner z _))
    (fun {_} w a v _ => full G φ ℏ L (outerMarks D B) (z ∘ Bᶜ.orderEmbOfFin rfl)
      (G.blockCoeff ℏ z u c B) hc (resize hi (innerMarks D B)) w a v)
  rw [inner_sum G φ ℏ L D _ u c hc (monotone_owner z) hi ho,slice,← he,full,
    Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hf : (unused q).Nonempty
  · rw [selected,count_owner,amplitude_residual G φ ℏ L hG hc _ _ _ _ q z
      (reads_owner z) (Finset.card_pos.mpr hf)]
    simp only [Function.comp_assoc,PairingData.blockCoeff]
  · simp [selected,output,hf]

end HTProof.Pairing.Marked
end
