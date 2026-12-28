module

public import HTProof.Fields.IntrinsicResidual

/-!
# A proper cut as an inner operation in the last exterior slot
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 175000
open Graph Graph.Defect Operator JetWord TensorProduct Koszul MvPolynomial
variable {n m h t r s k l : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))
  (x : Fin n → JetWord (ι ⊕ κ) (h+r)) (b : ℕ → R) (hc : 0 < r+s)
open LoopPolynomial

def full (E : Finset (Fin (k+1))) (w : Fin l → Fin (k+1))
    (a : Fin l → ι ⊕ κ) (v : Fin l → MvPolynomial (Fin (h+r)) ℂ) : Response σ R :=
  ∑ q : Matching w, last G A φ ℏ L D x (fun _ => b q.val.card)
    (a ∘ freeLabel q) (output G A E hc a q (tensorJets v))

variable (z : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
  (B : Finset (Fin (n+1))) (hi : B.card = k+1)

def blockCoeff (j : ℕ) : R :=
  let f := degree (Sum.elim G.odd A.odd) ∘ z
  collect f u c Bᶜ * (ℏ ^ loops B.card j * collect f u c B)

def slice : Response σ R :=
  let y := z ∘ B.orderEmbOfFin hi
  exteriorCrossing B u (rootDegree D B h t r s) •
      full G A φ ℏ L (outerMarks D B) (z ∘ Bᶜ.orderEmbOfFin rfl) (blockCoeff G A ℏ z u c B)
        hc (Marked.resize hi (innerMarks D B)) (JetWord.owner y) (JetWord.labels y) (jets y)

theorem isolate (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (ho : 0 < Bᶜ.card) (hm : D.Nonempty) (hd : 0 < h+t) (hL : 0 < L)
    (hz : Confined D (JetWord.owner z) (JetWord.labels z)) :
    selected D B hc G A φ ℏ z u c L = slice G A φ ℏ L D hc z u c B hi := by
  have he := reads_unique (sectionOwner (JetWord.owner z) hi) _ _ (z ∘ B.orderEmbOfFin hi)
    (section_mono _ hi (monotone_owner z)) (fun i => reads_section hi i (reads_owner z _))
    (fun {_} w a v _ => full G A φ ℏ L (outerMarks D B) (z ∘ Bᶜ.orderEmbOfFin rfl)
      (blockCoeff G A ℏ z u c B) hc (Marked.resize hi (innerMarks D B)) w a v)
  rw [selected_clusters G A φ ℏ L D hc z u c hm hi ho hd hL hz,slice,← he,full,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hf : (unused q).Nonempty
  · unfold cluster
    dsimp only
    rw [amplitude_residual G A φ ℏ L hG hA hd _ _ _ _ q z
      (reads_owner z) (Finset.card_pos.mpr hf)]
    simp only [Function.comp_assoc,blockCoeff]
  · simp [cluster,output,hf]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
