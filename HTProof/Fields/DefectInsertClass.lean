module

public import HTProof.Fields.DefectLastEval

/-!
# The contraction of some of the vertices as an interaction at the last vertex

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). Let words `x v` be at the vertices
outside a set of vertices, and words `y v` at the vertices in this set. The set is contracted to one
vertex, the last one. The sum over the matchings is `contracted`. It depends on the words `y v` only
through an interaction at the last vertex. If all of them are in the bulk, this is their bracket in
the bulk theory (`bulk_contract`). If at least one of them is on the defect, it is their
contribution to the component of the vector field on the defect (`defect_contract`).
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

/-- The sum over the matchings of the words `y v`, whose outputs are put at the last vertex of the
amplitude for the words `x v`. Here `E` is the set of the vertices of the words `y v` which are on
the defect. The coefficients of the words `x v` have the product `c` of parity `d`, and there is the
sign for moving it past the output. -/
def contracted : Response σ R :=
  interchange d (rootDegree E Finset.univ h t r s + 1 + ∑ i, u i) •
    full G φ ℏ L D x (fun m =>
      c * (ℏ ^ loops (k+1) m * collect (degree G.odd ∘ y) u v Finset.univ))
      hc E (JetWord.owner y) (JetWord.labels y) (jets y)

/-- **Contraction of words in the bulk**: the result is the linear map `bulkMap` for the words
`x v`, applied to the bracket of the words `y v`. -/
theorem bulk_contract (hu : Fin.last _ ∉ D)
    (hp : Profile (degree G.odd ∘ y) u (width ∅ h t r s)) :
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

/-- **Contraction of words of which at least one is on the defect**: the result is the linear map
`defectMap` for the words `x v`, applied to the contribution of the words `y v` to the vector field
on the defect, with the sign `faceSign`. -/
theorem defect_contract (he : E.Nonempty) (hk : 0 < k)
    (hp : Profile (degree G.odd ∘ y) u (width E h t r s)) :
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
