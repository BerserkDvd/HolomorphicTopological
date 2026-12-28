module

public import HTProof.Fields.IntrinsicPlanePair
public import HTProof.Fields.IntrinsicPlaneInsert

/-!
# The normal derivatives all belong to surviving bulk letters
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 170000
open MvPolynomial Graph Graph.Defect TensorProduct Marked Operator JetWord Koszul
open Graph.Defect.Intrinsic (extendIndex planePoly purePoly)
variable {n m k l h t r s : ℕ} {ι κ : Type}

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  {w : Fin l → Fin (n+1)} (a : Fin l → Label ι κ r) (p : Matching w)

theorem unsupported_insert (F : Graph (n+1) m) (E : Finset (Fin m)) (ρ : Fin k → Fin (n+1))
    (hc : 0 < r+s) (he : E ≠ Finset.univ) (P : Jets (Letter m (Fin k)) (h+r)) :
    insert Finset.univ F E (Function.Embedding.refl _) ρ t hc P = 0 := by
  have hs : ∀ q, symbol Finset.univ F E (h := h) t hc q = 0 := by
    intro q
    simp [symbol,Graph.Defect.Intrinsic.markedPoly,purePoly,he]
  rw [insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  generalize differences _ _ _ P = Q
  induction Q using MvPolynomial.induction_on' with
  | add Q U hQ hU => rw [map_add,hQ,hU,add_zero]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,← variablesOf_list,reduce_list,hs,map_zero,mul_zero,smul_zero]

variable (hw : wickFactor (oddPlaces (theory G.odd A r).odd a)
    ((theory G.odd A r).fields.coeff a) p ≠ 0)
include hw

theorem free_normals :
    arrange p (tensorJets (normalMonomial h ∘ asJet ∘ a)) =
      rename (fun i => (Sum.inr (Sum.inr i.1),i.2))
        (tensorJets (normalMonomial h ∘ asJet ∘ (a ∘ freeLabel p))) := by
  rw [arrange,tensorJets,tensorJets,map_prod,map_prod]
  symm
  refine Fintype.prod_of_injective _ (freeLabel p).injective _ _ ?_ ?_
  · intro i hi
    have hu : i ∉ unused p := fun hh => hi (freeLabel_surj p hh)
    simp [normalMonomial,normal_zero G A a p hw i hu]
  · intro i
    have he : places p (freeLabel p i) = .inr (.inr i) :=
      (places p).apply_symm_apply (.inr (.inr i))
    simp only [rename_rename,Function.comp_apply]
    congr 2
    funext j
    simp [he]

theorem arrange_lift (P : Jets (Fin l) h) :
    arrange p (liftJets h (asJet ∘ a) P) =
      rename (fun i => (Sum.inr (Sum.inr i.1),i.2))
        (tensorJets (normalMonomial h ∘ asJet ∘ (a ∘ freeLabel p))) *
        rename (extendDir r) (arrange p P) := by
  rw [liftJets,LinearMap.comp_apply,LinearMap.mulRight_apply,AlgHom.toLinearMap_apply,
    map_mul,free_normals G A a p hw,mul_comm,arrange,arrange,rename_rename,rename_rename]
  rfl

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
