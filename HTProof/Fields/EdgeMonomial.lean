module

public import HTProof.Fields.FieldIntegrals
public import HTProof.Fields.DiagonalJetAction

/-!
# Recovering an edge monomial from its two derivative words

Layer F, for D3. Taking the signed differences first preserves
the contraction. A monomial in the differences and the surviving
jets has exactly the powers encoded in the two words in D2.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph

variable {n m k H T : ℕ}

def edgeLift (m k H : ℕ) :
    EdgeJets m (Fin k) H →ₐ[ℂ] Jets (Letter m (Fin k)) H :=
  rename fun i => (Sum.elim Sum.inl (fun j => Sum.inr (Sum.inr j)) i.1,i.2)

theorem differences_lift (P : EdgeJets m (Fin k) H) :
    differences m (Fin k) H (edgeLift m k H P) = P := by
  have h : (differences m (Fin k) H).comp (edgeLift m k H) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨e|i,a⟩ <;> simp [edgeLift,differences]
  exact DFunLike.congr_fun h P

theorem applyI_lift (G : Graph (n+1) m) (hg : G.Connected) (hl : G.Laman H T)
    (ρ : Fin k → Fin (n+1)) (P : Jets (Letter m (Fin k)) H) :
    applyI G T ρ (edgeLift m k H (differences m (Fin k) H P)) = applyI G T ρ P := by
  apply MvPolynomial.funext
  intro x
  rw [eval_applyI G hg hl,eval_applyI G hg hl,← differences_eq, differences_lift,differences_eq]

theorem edgeLift_monomial (p : Powers m k H) :
    edgeLift m k H (monomial p 1) = withEdges (shiftWord p) (variablesOf (freeWord p)) := by
  apply MvPolynomial.funext
  intro x
  have he (q : List (Fin m × Fin H)) :
      (∏ i, x (Sum.inl (q.get i).1,(q.get i).2)) =
        eval (fun j => x (Sum.inl j.1,j.2)) (variablesOf q) := by
    simp only [variablesOf,map_list_prod,List.map_map,Function.comp_def,eval_X]
    conv_rhs => rw [← List.ofFn_get q,List.map_ofFn,List.prod_ofFn]
    rfl
  rw [edgeLift,eval_rename,eval_monomial,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    withEdges,map_mul,eval_rename,map_prod]
  simp only [eval_X]
  rw [he,freeWord,shiftWord,variablesOf_list,variablesOf_list,eval_monomial,eval_monomial,
    one_mul,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),mul_comm]
  let f : (Fin m × Fin H) ⊕ (Fin k × Fin H) → ℂ := Sum.elim
    (fun j => x (.inl j.1,j.2) ^ p (.inl j.1,j.2))
    (fun j => x (.inr (.inr j.1),j.2) ^ p (.inr j.1,j.2))
  refine Eq.trans (Fintype.prod_equiv (Equiv.sumProdDistrib _ _ _) _ f ?_) ?_
  · rintro ⟨e|i,a⟩ <;> rfl
  · rw [Fintype.prod_sum_type]
    rfl

end HTProof.Pairing
end
