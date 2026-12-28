module

public import HTProof.Fields.ExteriorChain
public import HTProof.Fields.WickComposition

/-!
# The action of an inserted momentum on the surviving jets

Layer F, for D3. The two ends of each exterior pair give the
source and target terms with opposite signs. Unpaired letters
at the same vertex give the remaining position derivative.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph
open scoped Classical

variable {k n m H T : ℕ}

theorem differences_withEdges (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H)) :
    differences m (Fin k) H (withEdges q (variablesOf l)) = edgeSymbol q l := by
  unfold withEdges variablesOf edgeSymbol
  rw [map_mul,map_prod,map_list_prod,map_list_prod,List.map_map,List.map_map]
  conv_rhs => rhs; rw [← List.ofFn_get q,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_def,rename_X,differences,aeval_X,Sum.elim_inl,Sum.elim_inr]
  rfl

variable (G : Graph (n+1) (m+1)) (C : Finset (Fin (n+1))) (ρ : Fin k → Fin (n+1))

def resolveMomentum (H : ℕ) : MvPolynomial (G.InsertionVar C H) ℂ →ₐ[ℂ]
    EdgeJets (G.edgeSet C)ᶜ.card (Fin k) H :=
  aeval (Sum.elim (positionVar ρ _) (shiftVar k))

theorem differences_inner (i : Fin C.card × Fin H) :
    differences _ _ _ (innerVariable ρ G C i) =
      resolveMomentum G C ρ H (G.momentumOperator C i) := by
  unfold innerVariable jetAt momentumOperator resolveMomentum
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,map_add,map_add,map_add,aeval_X,
    Sum.elim_inl,Finset.sum_sub_distrib,map_sub,add_comm (positionVar _ _ _) _,
    ← add_assoc,sub_eq_add_neg,map_sum,map_sum,map_sum,map_sum,map_sum,← Finset.sum_neg_distrib]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : G.src (G.outerEdge C e) = (innerVertex C i.1).val <;>
        simp [differences,remainingOwner,h,shiftVar]
    · refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : G.tgt (G.outerEdge C e) = (innerVertex C i.1).val <;>
        simp [differences,remainingOwner,h,shiftVar]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : ρ j = (innerVertex C i.1).val <;>
      simp [differences,remainingOwner,h,freeVar]

def outerJets (T : ℕ) (P : Jets (Stages G C (Fin k)) H) :
    EdgeJets (G.edgeSet C)ᶜ.card (Fin k) H :=
  differences _ _ _ (onBlock (G.induced C) T (C.orderEmbOfFin rfl).toEmbedding
    (remainingOwner ρ G C) P)

theorem outerJets_word (hd : 0 < H+T) (hi : (G.induced C).Laman H T)
    (q : List (Fin (m+1) × Fin H)) (l : List (Fin k × Fin H)) :
    outerJets G C ρ T (splitJets G C _ _ (edgeSymbol q l)) =
      edgeSymbol (G.outerWord C q.get) l *
        resolveMomentum G C ρ H (G.insertionPoly C T q.get) := by
  rw [edgeSymbol_eq,splitJets_wordJet,outerJets,onBlock_withEdges _ hi hd,map_mul,
    differences_withEdges,insertionPoly]
  congr 1
  exact (map_substituteI _ _ _ _ _ (differences_inner G C ρ) T).trans
    (map_substituteI _ _ _ _ _ (fun _ => rfl) T).symm

end HTProof.Pairing
end
