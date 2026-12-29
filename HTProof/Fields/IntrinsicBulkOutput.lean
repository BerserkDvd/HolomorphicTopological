module

public import HTProof.Fields.IntrinsicMixedOutput
public import HTProof.Fields.IntrinsicPurePhase

/-!
# The result of an inner graph in the bulk

Layer F, for statement D8 of `SPEC.md`, section 7. An inner graph is the graph on a contracted set
of vertices. If all its vertices are in the bulk and all letters are fields of the bulk, the
contraction and the result of the matching are those for a defect without fields of its own
(`insert_bulk`, `output_bulk`), which are defined in `DefectReduce.lean` and `DefectOutput.lean`.
The scalars are the pairings of `G`, there are no defect edges, and the sign `faceOrientation` of
such a graph with `τ = 0` is one.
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

/-- The contraction of a graph without vertices on the defect is the map `Marked.insert` for a
defect without fields of its own. -/
theorem insert_bulk (hc : 0 < r+s) (F : Graph (n+1) m) (ρ : Fin l → Fin (n+1))
    (P : Jets (Letter m (Fin l)) (h+r)) :
    Transfer.insert ∅ F ∅ (Function.Embedding.refl _) ρ t hc P =
      Marked.insert ∅ F (Function.Embedding.refl _) ρ t hc P := by
  have hs : Transfer.symbol ∅ F ∅ (h := h) t hc = Marked.symbol ∅ F t hc := by
    funext q
    simp only [Transfer.symbol,Marked.symbol,Finset.not_nonempty_empty,↓reduceDIte]
  simp only [Transfer.insert,Transfer.reduce,Marked.insert,Marked.reduce,hs]

/-- **The result of a matching of fields of the bulk at vertices in the bulk** is that for a defect
without fields of its own. -/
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
