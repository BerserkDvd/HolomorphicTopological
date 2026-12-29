module

public import HTProof.Universal.VariableSubset
public import HTProof.Fields.IntrinsicWordSum

/-!
# The fields of the defect have only derivatives along the defect

Layer F, for statement D8 of `SPEC.md`, section 7. A field of the defect has holomorphic derivatives
only in the `h` directions along the defect. For a polynomial in the derivatives of letters this is
the condition that it contains only the variables with the property `valid`. The space of these
polynomials is `permitted (valid h r a)`.

* `input_mem`: the derivatives in the words of the two couplings have this property.
* `arrange_mem`: the property is preserved if a matching sorts the letters into pairs and remaining
  letters and the derivatives of the paired letters are replaced by derivatives in the shifts of the
  edges.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume.JetsAllowed
open scoped Classical
set_option maxHeartbeats 125000
open MvPolynomial Graph Graph.Defect Operator JetWord TensorProduct Koszul VariableSubset
variable {ι κ : Type} {h t r s l k m n : ℕ}

/-- The derivative of the letter `x.1` in the direction `x.2` is permitted: if the letter is a field
of the defect, the direction is along the defect. -/
def valid (h r : ℕ) (a : Fin l → ι ⊕ κ) (x : Fin l × Fin (h+r)) : Prop :=
  (a x.1).isRight → x.2.val < h

/-- The same condition for the letters in polynomials in the shifts of `m` edges and in the
derivatives of letters. All derivatives in the shifts are permitted. -/
def validEdge (m h r : ℕ) (a : Fin l → ι ⊕ κ)
    (x : (Fin m ⊕ Fin l) × Fin (h+r)) : Prop :=
  ∀ i, x.1 = Sum.inr i → (a i).isRight → x.2.val < h

/-- If the derivatives in all words are permitted, so are those in their product. -/
theorem tensor_mem (z : Fin n → JetWord (ι ⊕ κ) (h+r))
    (hz : ∀ v i, ((z v).label i).isRight → (z v).jet i ∈ permitted (fun j => j.val < h)) :
    tensorJets (jets z) ∈ permitted (valid h r (JetWord.labels z)) := by
  rw [tensorJets]
  apply product_mem
  intro i _
  by_cases hi : (JetWord.labels z i).isRight
  · refine map_mem _ _ _ ?_ (hz _ _ hi)
    intro j hj
    rw [rename_X]
    exact var_mem _ _ (fun _ => hj)
  · refine map_mem _ _ _ ?_ (any_mem _)
    intro j _
    rw [rename_X]
    exact var_mem _ _ (fun hx => (hi hx).elim)

/-- The derivatives in words of the bulk theory and in words on the defect are permitted. -/
theorem input_mem (z : Fin n → WordSum.Letter ι κ h r) :
    tensorJets (jets (WordSum.flatten ∘ z)) ∈
      permitted (valid h r (JetWord.labels (WordSum.flatten ∘ z))) := by
  apply tensor_mem
  intro v
  simp only [Function.comp_apply,WordSum.flatten]
  cases z v with
  | inl x => simp [bulkWord]
  | inr y =>
    intro i hi
    change (asJet (y.label i)).1.isRight = true at hi
    have he : (asJet (y.label i)).2 = 0 := by
      cases hy : y.label i with
      | inl a => simp [hy,asJet] at hi
      | inr => rfl
    change rename (Fin.castAdd r) (y.jet i) *
      (∏ j, MvPolynomial.X (Fin.natAdd h j) ^ (asJet (y.label i)).2 j) ∈ _
    simp only [he,Pi.zero_apply,pow_zero,Finset.prod_const_one,mul_one]
    refine map_mem _ _ _ ?_ (any_mem _)
    intro j _
    rw [rename_X]
    exact var_mem _ _ j.isLt

/-- **Permitted derivatives after a matching.** The letters are sorted into pairs and remaining
letters, and the derivatives of the paired letters are replaced by derivatives in the shifts of the
edges. -/
theorem arrange_mem {w : Fin l → Fin (n+1)} (p : Matching w) (a : Fin l → ι ⊕ κ)
    {P : Jets (Fin l) (h+r)} (hp : P ∈ permitted (valid h r a)) :
    differences _ _ _ (arrange p P) ∈
      permitted (validEdge p.val.card h r (a ∘ freeLabel p)) := by
  refine map_mem _ _ ((differences _ _ _).comp (arrange p)) ?_ hp
  rintro ⟨i,j⟩ hij
  rw [AlgHom.comp_apply,arrange,rename_X,differences,aeval_X]
  simp only [Prod.map_fst,Prod.map_snd,id_eq]
  obtain ⟨v,rfl⟩ := (places p).symm.surjective i
  rw [Equiv.apply_symm_apply]
  rcases v with e|e|v
  · exact var_mem _ _ (by simp [validEdge])
  · exact Submodule.neg_mem _ (var_mem _ _ (by simp [validEdge]))
  · exact var_mem _ _ (by simpa [validEdge,valid,places,position] using hij)

end HTProof.Pairing.Defect.Intrinsic.Volume.JetsAllowed
end
