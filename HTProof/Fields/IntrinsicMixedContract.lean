module

public import HTProof.Fields.IntrinsicLastParity
public import HTProof.Fields.IntrinsicValidClass
public import HTProof.Fields.IntrinsicValidOutput

/-!
# Mixed inner graphs insert the vector field on the defect at the last vertex

Layer F, for statement D8 of `SPEC.md`, section 7. The inner graphs are the graphs on a contracted
set of vertices, with words `y` at these vertices. `contracted` is the sum over all matchings of the
words `y`, where the result of a matching is placed at the last vertex of a graph with the words `x`
at the other vertices, at the scale `L`. The coefficients of all words and the signs for moving them
are included.

`mixed_contract`: let the words `y` be at vertices in the bulk and on the defect, and let the fields
of the defect be at vertices on the defect and have no normal derivatives. Then this sum is the
amplitude with the terms `etaTerm` of the vector field on the defect at the last vertex, summed over
the matchings of `y`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 180000
open Graph Graph.Defect Operator JetWord TensorProduct Koszul MvPolynomial
variable {n m h t r s k l : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))
  (x : Fin n → JetWord (ι ⊕ κ) (h+r)) (b : ℕ → R) (a : Fin l → ι ⊕ κ)
open LoopPolynomial
variable (ht : 0 < h+t) (hc : 0 < r+s) (hL : 0 < L) (hn : 0 < n) (hd : D.Nonempty)

variable (d : ℕ) (c : R) (E : Finset (Fin (k+1))) (y : Fin (k+1) → JetWord (ι ⊕ κ) (h+r))
  (u : Fin (k+1) → ℕ) (v : Fin (k+1) → R)

/-- The sum over the matchings of the words `y`, with the coefficients `v` of the parities `u`, of
the amplitude with the result of the matching at the last vertex and the words `x` at the other
vertices. `c` is the product of the coefficients of `x`, and `d` is its parity. `E` contains the
vertices of the words `y` on the defect. -/
def contracted : Response σ R :=
  interchange d (rootDegree E Finset.univ h t r s + 1 + ∑ i, u i) •
    full G A φ ℏ L D x (fun m =>
      c * (ℏ ^ loops (k+1) m * collect (degree (Sum.elim G.odd A.odd) ∘ y) u v Finset.univ))
      hc E (JetWord.owner y) (JetWord.labels y) (jets y)

/-- **The inner graphs with vertices in the bulk and on the defect** insert the sum of their terms
`etaTerm` in the vector field at the last vertex. -/
theorem mixed_contract (he : E.Nonempty) (hu : Eᶜ.Nonempty)
    (hp : Profile (degree (Sum.elim G.odd A.odd) ∘ y) u (width E h t r s))
    (hf : Confined E (JetWord.owner y) (JetWord.labels y))
    (hv : tensorJets (jets y) ∈ VariableSubset.permitted (JetsAllowed.valid h r (JetWord.labels y))) :
    LoopPolynomial.carry (defectMap G A φ ℏ L D x (Marked.crossed d c) ht hc hL hn hd)
      (∑ q, etaTerm E he hu hc G A (faceOrientation h t r s) ℏ y u v q) =
    contracted G A φ ℏ L D x hc d c E y u v := by
  rw [map_sum,contracted,full,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [etaTerm_output]
  by_cases hz : output G A E hc (JetWord.labels y) q (tensorJets (jets y)) = 0
  · simp [hz]
  have ho := output_pos G A (JetWord.labels y) E hc q _ hz
  have hm := JetsAllowed.output_mem E hc he G A q (JetWord.labels y) hf hv
  have hs := output_cross G A (JetWord.labels y) E hc u q _ ht he d
    (by rw [count_owner]; exact hp) hz
  rw [dite_eq_left ho,carry_tmul,defectMap_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ ho hm,
    last_cross,hs]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
