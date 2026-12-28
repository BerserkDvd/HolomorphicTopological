module

public import HTProof.Fields.DefectLastEval

/-!
# Inserting an interaction

Section 7, D3. After summing over the inner matchings, the exterior
evaluation acts on one tensor in the bulk or defect quotient.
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
  (hG : G.fields.Compatible) (hc : 0 < r+s) (hL : 0 < L) (hn : 0 < n) (hd : D.Nonempty)
  (d : ℕ) (c : R) (E : Finset (Fin (k+1))) (y : Fin (k+1) → JetWord ι (h+r))
  (u : Fin (k+1) → ℕ) (v : Fin (k+1) → R)

def contracted : Response σ R :=
  interchange d (rootDegree E Finset.univ h t r s + 1 + ∑ i, u i) •
    full G φ ℏ L D x (fun m =>
      c * (ℏ ^ loops (k+1) m * collect (degree G.odd ∘ y) u v Finset.univ))
      hc E (JetWord.owner y) (JetWord.labels y) (jets y)

theorem bulk_contract (hu : Fin.last _ ∉ D)
    (hp : Profile (degree G.odd ∘ y) u (profile ∅ h t r s)) :
    LoopPolynomial.carry (bulkMap G φ ℏ L D x (crossed d c) hG hc hL hn hd hu)
      (G.wordBracket (by omega) y u v ℏ) =
    contracted G φ ℏ L D x hc d c ∅ y u v := by
  rw [← output_bracket G hc y u v ℏ,map_sum,contracted,full,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hz : output G ∅ hc (JetWord.labels y) q (tensorJets (jets y)) = 0
  · simp [hz]
  have hf := output_pos G _ hc _ q _ hz
  rw [carry_tmul,bulkMap_class _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf,last_cross,
    output_cross G _ hc (JetWord.labels y) u q _ d (by rw [count_owner]; exact hp) hz,PairingData.matchWeight]

theorem defect_contract (he : E.Nonempty) (hk : 0 < k)
    (hp : Profile (degree G.odd ∘ y) u (profile E h t r s)) :
    LoopPolynomial.carry (defectMap G φ ℏ L D x (crossed d c) hG hc hL hn hd)
      (faceSign E h t r s • ∑ q, etaTerm E he hc G ℏ y u v q) =
    contracted G φ ℏ L D x hc d c E y u v := by
  rw [Finset.smul_sum,map_sum,contracted,full,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← output_eta G E hc y u v ℏ he hk q]
  by_cases hz : output G E hc (JetWord.labels y) q (tensorJets (jets y)) = 0
  · simp [hz]
  have hf := output_pos G _ hc _ q _ hz
  rw [dite_eq_left hf,carry_tmul,defectMap_pack,last_cross,
    output_cross G _ hc (JetWord.labels y) u q _ d (by rw [count_owner]; exact hp) hz,PairingData.matchWeight]

end HTProof.Pairing.Marked
end
