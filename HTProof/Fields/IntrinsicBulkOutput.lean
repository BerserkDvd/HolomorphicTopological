module

public import HTProof.Fields.IntrinsicMixedContract

/-!
# Reduction to the ordinary bulk output on an unmarked cluster
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 160000
open Graph Graph.Defect Operator JetWord TensorProduct Koszul MvPolynomial
variable {n m h t r s k l : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))
  (x : Fin n → JetWord (ι ⊕ κ) (h+r)) (b : ℕ → R) (a : Fin l → ι ⊕ κ)
open LoopPolynomial

theorem insert_bulk (hc : 0 < r+s) (F : Graph (n+1) m) (ρ : Fin l → Fin (n+1))
    (P : Jets (Letter m (Fin l)) (h+r)) :
    Transfer.insert ∅ F ∅ (Function.Embedding.refl _) ρ t hc P =
      Marked.insert ∅ F (Function.Embedding.refl _) ρ t hc P := by
  have hs : Transfer.symbol ∅ F ∅ (h := h) t hc = Marked.symbol ∅ F t hc := by
    funext q
    simp only [Transfer.symbol,Marked.symbol,Finset.not_nonempty_empty,↓reduceDIte]
  simp only [Transfer.insert,Transfer.reduce,Marked.insert,Marked.reduce,hs]

theorem output_bulk (hc : 0 < r+s) {w : Fin l → Fin (n+1)} (a : Fin l → ι)
    (p : Matching w) (P : Jets (Fin l) (h+r)) :
    output G A ∅ hc (Sum.inl ∘ a) p P = Marked.output G ∅ hc a p P := by
  have hp : pair G A ∅ w (Sum.inl ∘ a) = G.fields.coeff a := by
    funext e
    simp [pair,Fields.coeff,PairingData.fields]
  have he : colors ∅ w (Sum.inl (β := κ) ∘ a) p = ∅ := by
    ext i
    simp [colors,intrinsicEdge]
  have ho : oddPlaces (Sum.elim G.odd A.odd) (Sum.inl ∘ a) = oddPlaces G.odd a := rfl
  simp only [output,Marked.output,he,insert_bulk,hp,ho,
    show faceSign ∅ h t r s (n := n+1) = 1 by simp [faceSign],one_smul]
  split
  · by_cases hs : Graph.Defect.Intrinsic.tau ∅ (graph p) ∅ Finset.univ h t r s = 0
    · rw [Transfer.faceScalar,ite_eq_left hs,unmarked_sign _ (by omega) hs,one_mul]
    · have ht : Graph.Defect.tau ∅ (graph p) Finset.univ h t r s ≠ 0 := by
        simpa [Graph.Defect.Intrinsic.tau] using hs
      rw [Marked.insert_zero _ _ _ _ _ ht,smul_zero,smul_zero]
  · rfl

end HTProof.Pairing.Defect.Intrinsic.Volume
end
