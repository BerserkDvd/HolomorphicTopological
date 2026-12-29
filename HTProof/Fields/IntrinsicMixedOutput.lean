module

public import HTProof.Fields.IntrinsicCutOutput
public import HTProof.Fields.IntrinsicMixedSymbol

/-!
# The result of a graph with bulk and defect vertices as an interaction on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. The result `output` of a matching is a polynomial
in the derivatives of the remaining letters. `defectClass` maps such a polynomial to an interaction
on the defect. A monomial in which a field of the defect has a normal derivative is mapped to zero.

`mixed_output`, `etaTerm_output`: for a matching whose graph has vertices in the bulk and on the
defect, the interaction of its result, times the power of the loop parameter and the coefficients of
the words, is its term `etaTerm` in the vector field on the defect, with the signs
`faceOrientation`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 750000
open Graph Graph.Defect Operator JetWord TensorProduct Koszul MvPolynomial
variable {n m h t r s k l : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1))) (hc : 0 < r+s)

variable (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (a : Fin l → ι ⊕ κ)
  {w : Fin l → Fin (n+1)} (p : Matching w)
open Transfer

/-- The interaction on the defect which is given by a polynomial in the derivatives of the letters
`a`. This is `realize` without the factor `(vertexFactor h)⁻¹`, which is already contained in
`output`. -/
def defectClass (hl : 0 < l) : Jets (Fin l) (h+r) →ₗ[ℂ] Local G.odd A r :=
  vertexFactor h • realize A a hl G.odd

/-- The interaction of a monomial. It is zero if a field of the defect has a normal derivative in
it. -/
theorem defectClass_monomial (hl : 0 < l) (d : Fin l × Fin (h+r) →₀ ℕ) :
    defectClass G A a hl (monomial d 1) = projectWord A (packed a hl d) G.odd := by
  rw [defectClass,LinearMap.smul_apply,realize_monomial,smul_smul,
    mul_inv_cancel₀ (vertexFactor_ne h),one_smul]

/-- The interaction of the result of a matching whose graph is connected and has vertices in the
bulk and on the defect. It is given by the polynomial `outputSymbol` of the vector field, times the
sign `faceOrientation` of the graph and the Wick factor. -/
theorem mixed_output (hg : (graph p).Connected) (hf : 0 < (unused p).card)
    (P : Jets (Fin l) (h+r)) :
    defectClass G A (a ∘ freeLabel p) hf (output G A D hc a p P) =
      (sign D (colors D w a p) 1 h t r s *
        wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p) •
      realize A (a ∘ freeLabel p) hf G.odd
        (outputSymbol D hd hu (freeOwner p) (graph p) hg (colors D w a p) (allowed D w a p)
          hc t (differences _ _ _ (arrange p P))) := by
  have hn : p.val.Nonempty := by
    have hi := Finset.card_pos.mpr hd
    have hj := Finset.card_pos.mpr hu
    have hh : D.card + Dᶜ.card = n+1 := by simp
    have he : n+1 ≤ p.val.card+1 := edge_bound _ hg
    exact Finset.card_pos.mp (by omega)
  rw [output,ite_eq_left ⟨hn,hg,Finset.card_pos.mp hf⟩]
  dsimp only
  rw [map_smul,insert_mixed _ _ _ _ _ _ hg hd hu (allowed D w a p),defectClass,
    LinearMap.smul_apply,map_smul,smul_smul (vertexFactor h),mul_inv_cancel₀ (vertexFactor_ne h),one_smul,faceScalar]
  split
  · rfl
  · rename_i ht
    rw [mixed_zero _ _ _ _ _ hg hd hu (allowed D w a p) ht,map_zero,smul_zero,smul_zero]

variable (z : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ)
  (c : Fin (n+1) → R)

/-- **The term of a matching in the vector field on the defect** is the interaction of its result,
times the power of the loop parameter and the coefficients of the words. -/
theorem etaTerm_output (p : Matching (JetWord.owner z)) :
    etaTerm D hd hu hc G A (faceOrientation h t r s) ℏ z u c p =
      if hf : 0 < (unused p).card then
        defectClass G A (JetWord.labels z ∘ freeLabel p) hf
          (output G A D hc (JetWord.labels z) p (tensorJets (jets z))) ⊗ₜ[ℂ]
          (ℏ ^ loops (n+1) p.val.card * collect (degree (Sum.elim G.odd A.odd) ∘ z) u c Finset.univ)
      else 0 := by
  by_cases hf : 0 < (unused p).card
  · rw [dite_eq_left hf]
    by_cases hg : (graph p).Connected
    · rw [etaTerm,dite_eq_left ⟨hg,hf⟩,mixed_output G A D hc hd hu _ p hg hf,
        TensorProduct.smul_tmul']
      rfl
    · simp [etaTerm,output,hg]
  · simp [etaTerm,hf]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
