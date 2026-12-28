module

public import HTProof.Fields.IntrinsicBulkOutput

/-!
# Inserting the ordinary bulk bracket in a two-species exterior amplitude
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 135000
open Graph Graph.Defect Operator JetWord TensorProduct Koszul MvPolynomial
variable {n m h t r s k l : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))
  (x : Fin n → JetWord (ι ⊕ κ) (h+r)) (b : ℕ → R) (a : Fin l → ι ⊕ κ)
open LoopPolynomial
variable (ht : 0 < h+t) (hc : 0 < r+s) (hL : 0 < L) (hn : 0 < n) (hd : D.Nonempty)
  (d : ℕ) (c : R) (y : Fin (k+1) → JetWord ι (h+r))
  (u : Fin (k+1) → ℕ) (v : Fin (k+1) → R)

theorem bulk_contract (hu : Fin.last _ ∉ D)
    (hp : Profile (degree G.odd ∘ y) u (profile ∅ h t r s)) :
    LoopPolynomial.carry (bulkMap G A φ ℏ L D x (Marked.crossed d c) ht hc hL hn hd hu)
      (G.wordBracket (by omega) y u v ℏ) =
    contracted G A φ ℏ L D x hc d c ∅ (bulkWord κ ∘ y) u v := by
  have hw : JetWord.labels (bulkWord κ ∘ y) = Sum.inl ∘ JetWord.labels y := rfl
  have hj : jets (bulkWord κ ∘ y) = jets y := rfl
  have he : degree (Sum.elim G.odd A.odd) ∘ (bulkWord κ ∘ y) = degree G.odd ∘ y := rfl
  rw [← Marked.output_bracket G hc y u v ℏ,map_sum,contracted,hw,hj,he]
  change _ = _ • full G A φ ℏ L D x _ hc ∅ (JetWord.owner y)
    (Sum.inl ∘ JetWord.labels y) (jets y)
  rw [full,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [output_bulk,Function.comp_assoc Sum.inl]
  by_cases hz : Marked.output G ∅ hc (JetWord.labels y) q (tensorJets (jets y)) = 0
  · simp [hz]
  have hf := Marked.output_pos G _ hc _ q _ hz
  rw [carry_tmul,bulkMap_class _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf,last_cross,
    show oddPlaces (Sum.elim G.odd A.odd) (Sum.inl ∘ (JetWord.labels y ∘ freeLabel q)) =
      oddPlaces G.odd (JetWord.labels y ∘ freeLabel q) from rfl,
    Marked.output_cross G _ hc (JetWord.labels y) u q _ d (by rw [count_owner]; exact hp) hz,
    PairingData.matchWeight]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
