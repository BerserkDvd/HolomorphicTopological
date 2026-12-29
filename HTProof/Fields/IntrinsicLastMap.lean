module

public import HTProof.Fields.IntrinsicLastRule
public import HTProof.Fields.IntrinsicMixedOutput

/-!
# The amplitude as a linear map of the interaction at the last vertex

Layer F, for statement D8 of `SPEC.md`, section 7. The amplitude `last` is the sum over the
connected graphs at the scale `L` with the words `x` at the first `n` vertices. By
`IntrinsicLastRule.lean` it depends on the word at the last vertex only through its interaction.

* `bulkMap` is the linear map on the interactions in the bulk, for a last vertex in the bulk.
* `defectMap` is the linear map on the interactions on the defect. It is used for a last vertex on
  the defect.
* `bulkMap_word`, `bulkMap_class`, `defectMap_word`, `defectMap_monomial`: the values on words and
  on polynomials in the derivatives of given letters.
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

/-- **The amplitude at the scale `L` as a linear map of the interaction at the last vertex**, which
is in the bulk. The other vertices carry the words `x`, and `b j` is the coefficient for a last word
with `j` odd letters. -/
def bulkMap (ht : 0 < h+t) (hc : 0 < r+s) (hL : 0 < L)
    (hn : 0 < n) (hd : D.Nonempty) (hu : Fin.last _ ∉ D) :
    In G.odd (h+r) →ₗ[ℂ] Response σ R :=
  PairingData.descend (G := G) (bulkRule G A φ ℏ L D x b ht hc hL hn hd hu)

/-- The value on the interaction of the word `y`. -/
theorem bulkMap_word (hu : Fin.last _ ∉ D) (y : JetWord ι (h+r)) :
    bulkMap G A φ ℏ L D x b ht hc hL hn hd hu (G.wordClass y) =
      last G A φ ℏ L D x b (Sum.inl ∘ y.label) (tensorJets y.jet) := by
  rw [bulkMap,PairingData.descend_word]
  rfl

/-- The value on the interaction with the letters `z` and the polynomial `P` in their
derivatives. -/
theorem bulkMap_class (hu : Fin.last _ ∉ D) (z : Fin l → ι) (hl : 0 < l) (P : Jets (Fin l) (h+r)) :
    bulkMap G A φ ℏ L D x b ht hc hL hn hd hu (G.realizeClass z (jetClass _ _ P)) =
      last G A φ ℏ L D x b (Sum.inl ∘ z) P := by
  rw [← separate_sum P,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul,map_smul,map_smul,map_smul]
  exact congrArg (P.coeff m.val • ·) (bulkMap_word G A φ ℏ L D x b ht hc hL hn hd hu
    ⟨l,hl,z,Pairing.separate m.val⟩)

/-- **The amplitude at the scale `L` as a linear map of an interaction on the defect** at the last
vertex. The other vertices carry the words `x`, and `b j` is the coefficient for a last word with
`j` odd letters. -/
def defectMap (ht : 0 < h+t) (hc : 0 < r+s) (hL : 0 < L)
    (hn : 0 < n) (hd : D.Nonempty) : Local G.odd A r →ₗ[ℂ] Response σ R :=
  PairingData.descend (G := theory G.odd A r) (defectRule G A φ ℏ L D x b ht hc hL hn hd)

/-- The value on the interaction of the word `y` on the defect. -/
theorem defectMap_word (y : JetWord (Label ι κ r) h) :
    defectMap G A φ ℏ L D x b ht hc hL hn hd ((theory G.odd A r).wordClass y) =
      last G A φ ℏ L D x b (defectWord y).label (tensorJets (defectWord y).jet) := by
  refine (PairingData.descend_word (G := theory G.odd A r)
    (defectRule G A φ ℏ L D x b ht hc hL hn hd) y).trans ?_
  change last G A φ ℏ L D x b _ (Marked.liftJets h (asJet ∘ y.label) (tensorJets y.jet)) = _
  rw [Marked.lift_tensor]
  rfl

/-- The value on the interaction of the monomial `d` in the derivatives of the letters `a`, if the
fields of the defect have no normal derivatives in it. -/
theorem defectMap_monomial (hl : 0 < l) (d : Fin l × Fin (h+r) →₀ ℕ)
    (hv : ∀ i, asJet (project ((packed a hl d).label i)) = (packed a hl d).label i) :
    defectMap G A φ ℏ L D x b ht hc hL hn hd (defectClass G A a hl (monomial d 1)) =
      last G A φ ℏ L D x b a (monomial d 1) := by
  rw [defectClass_monomial,projectWord,ite_eq_left hv,defectMap_word]
  have hh : defectWord (⟨_,(packed a hl d).pos,project ∘ (packed a hl d).label,
        (packed a hl d).jet⟩ : JetWord (Label ι κ r) h) = liftWord (packed a hl d) := by
    rw [defectWord,show asJet ∘ (project ∘ (packed a hl d).label) =
      (packed a hl d).label from funext hv]
  rw [hh,lift_packed]
  simp only [tensor_separate]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
