module

public import HTProof.Fields.IntrinsicPermittedJets
public import HTProof.Fields.IntrinsicWordSum

/-!
# Intrinsic letters have only tangential derivatives before the collision
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume.JetsAllowed
open scoped Classical
set_option maxHeartbeats 125000
open MvPolynomial Graph Graph.Defect Operator JetWord TensorProduct Koszul
variable {ι κ : Type} {h t r s l k m n : ℕ}

def valid (h r : ℕ) (a : Fin l → ι ⊕ κ) (x : Fin l × Fin (h+r)) : Prop :=
  (a x.1).isRight → x.2.val < h

def validEdge (m h r : ℕ) (a : Fin l → ι ⊕ κ)
    (x : (Fin m ⊕ Fin l) × Fin (h+r)) : Prop :=
  ∀ i, x.1 = Sum.inr i → (a i).isRight → x.2.val < h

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
