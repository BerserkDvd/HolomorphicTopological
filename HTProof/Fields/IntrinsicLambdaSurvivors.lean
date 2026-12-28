module

public import HTProof.Fields.IntrinsicLambdaFree

/-!
# Equivariance of the surviving jet variables at arbitrary momentum

The edge polynomial is unchanged by a permutation of the free indices.
Renaming those variables therefore commutes with the momentum substitution.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
set_option maxHeartbeats 900000
variable {ι κ R : Type} {n m m' k k' l h t r s : ℕ}

open Marked
variable (odd : ι → Bool) (A : PairingData κ h t) (D : Finset (Fin (n+1)))
  (hc : 0 < r+s) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (μ : Fin (n+1) → Lambda.Mom (h+r))
  (a : Fin k → ι ⊕ κ) (ρ : Fin k → Fin (n+1)) (hk : 0 < k)
  (G : Graph (n+1) m) (E : Finset (Fin m)) (hg : G.Connected) (had : E ⊆ G.edgeSet D)


theorem reduce_free (τ : Equiv.Perm (Fin k)) (t : ℕ) (Q : EdgeJets m (Fin k) (h+r)) :
    reduce D G E hc hg hd hu had (Defect.Momentum.source (ρ ∘ τ.symm) μ) t
        (freeMove τ m (h+r) Q) =
      rename (Prod.map τ id) (reduce D G E hc hg hd hu had (Defect.Momentum.source ρ μ) t Q) := by
  have he : (rename (Prod.map τ id)).comp (aeval (Defect.Momentum.source ρ μ)) =
      aeval (Defect.Momentum.source (ρ ∘ τ.symm) μ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X,Defect.Momentum.source,map_add,rename_C,jetAt,map_sum]
    congr 1
    refine Fintype.sum_equiv τ _ _ fun j => ?_
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    split <;> simp
  induction Q using wordJet_induction with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | word q P =>
    have eq : freeMove τ m (h+r) (wordJet q P) =
        wordJet q (rename (Prod.map τ id) P) := by
      rw [freeMove,wordJet,wordJet,map_mul,map_prod,rename_rename,rename_rename]
      simp only [rename_X]
      rfl
    have hq (U : Jets (Fin k) (h+r)) : wordJet q U = wordJet (List.ofFn q).get U := by
      simp [wordJet,← List.prod_ofFn]
    rw [eq,hq,hq P,reduce_word,reduce_word,map_mul,← AlgHom.comp_apply,he]

theorem act_free (τ : Equiv.Perm (Fin k)) (t : ℕ) (U : Jets (Letter m (Fin k)) (h+r)) :
    act D G E hc hg hd hu had (ρ ∘ τ.symm) μ t
        (rename (Prod.map (moveSlots (Equiv.refl _) τ) id) U) =
      rename (Prod.map τ id) (act D G E hc hg hd hu had ρ μ t U) := by
  rw [act,act,LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply,freeMove_differences,reduce_free]

def exterior :=
  (toClass odd A a hk μ).comp (act D G E hc hg hd hu had ρ μ t)

theorem exterior_free (τ : Fin k ≃ Fin k') (b : Fin k' → ι ⊕ κ)
    (ρ' : Fin k' → Fin (n+1)) (hk' : 0 < k')
    (hb : ∀ i, b (τ i) = a i) (hr : ∀ i, ρ' (τ i) = ρ i)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    exterior odd A D hc hd hu μ b ρ' hk' G E hg had
        (rename (Prod.map (moveSlots (Equiv.refl _) τ) id) U) =
      letterSign (oddPlaces (Sum.elim odd A.odd) a) τ •
        exterior odd A D hc hd hu μ a ρ hk G E hg had U := by
  have he : k = k' := by simpa using Fintype.card_congr τ
  subst k'
  have h₁ : b = a ∘ τ.symm := funext fun i => by simpa using hb (τ.symm i)
  have h₂ : ρ' = ρ ∘ τ.symm := funext fun i => by simpa using hr (τ.symm i)
  rw [h₁,h₂]
  simp only [exterior,toClass,LinearMap.comp_apply,act_free,pack_move,map_smul]

end HTProof.Pairing.Defect.Intrinsic.Momentum
end
