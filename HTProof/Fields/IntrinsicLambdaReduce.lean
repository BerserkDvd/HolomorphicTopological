module

public import HTProof.Fields.IntrinsicLambdaIntegration
public import HTProof.Fields.DefectIdentify

/-!
# Linear action on shift and survivor variables

Section 7, F2. Reduce a shift monomial by the mixed polynomial.
Permutation invariance of the shift list identifies this linear
map with the coefficient expansion of the mixed bracket.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
namespace Momentum
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Defect.Momentum
variable {ι κ R : Type} {n m k h t r s : ℕ}
open Marked
variable (D : Finset (Fin (n+1))) (G : Graph (n+1) m) (E : Finset (Fin m))
  (hc : 0 < r+s) (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (had : E ⊆ G.edgeSet D)
variable (v : Fin (n+1) × Fin (h+r) → Jets (Fin k) (h+r))

def reduce (t : ℕ) : EdgeJets m (Fin k) (h+r) →ₗ[ℂ] Jets (Fin k) (h+r) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    let w := (Finsupp.toMultiset d).toList
    variablesOf (w.filterMap freePart) * aeval v (symbol D G E hc hg hd hu had t (w.filterMap edgePart))

theorem reduce_list (w : List ((Fin m ⊕ (Fin k)) × Fin (h+r))) :
    reduce D G E hc hg hd hu had v t (variablesOf w) =
      variablesOf (w.filterMap freePart) * aeval v (symbol D G E hc hg hd hu had t (w.filterMap edgePart)) := by
  obtain ⟨d,hmon,hp⟩ := variablesOf_monomial w
  have he : reduce D G E hc hg hd hu had v t (monomial d 1) =
      variablesOf ((Finsupp.toMultiset d).toList.filterMap freePart) *
        aeval v (symbol D G E hc hg hd hu had t ((Finsupp.toMultiset d).toList.filterMap edgePart)) :=
    Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
  rw [hmon,he,symbol_perm D G E hc hg hd hu had (hp.filterMap edgePart),variablesOf,variablesOf,
    ((hp.filterMap freePart).map _).prod_eq]

theorem reduce_word (q : List (Fin m × Fin (h+r))) (P : Jets (Fin k) (h+r)) :
    reduce D G E hc hg hd hu had v t (wordJet q.get P) =
      P * aeval v (symbol D G E hc hg hd hu had t q) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => unfold wordJet at *; rw [map_add,add_mul,map_add,hp,hq,add_mul]
  | monomial d c =>
    have hs : wordJet q.get (monomial d c : Jets (Fin k) (h+r)) =
        c • wordJet q.get (monomial d 1 : Jets (Fin k) (h+r)) := by
      rw [wordJet,wordJet,show monomial d c = c • monomial d (1 : ℂ) by
        rw [← map_smul,smul_eq_mul,mul_one],map_smul,smul_mul_assoc]
    rw [hs,map_smul,show monomial d c = c • monomial d (1 : ℂ) by
      rw [← map_smul,smul_eq_mul,mul_one],smul_mul_assoc,← variablesOf_list]
    let l := (Finsupp.toMultiset d).toList
    let f := fun i : (Fin k) × Fin (h+r) => (Sum.inr (α := Fin m) i.1,i.2)
    let g := fun i : Fin m × Fin (h+r) => (Sum.inl (β := (Fin k)) i.1,i.2)
    have he : wordJet q.get (variablesOf l) = variablesOf (l.map f ++ q.map g) := by
      rw [wordJet,variablesOf,variablesOf,List.map_append,List.prod_append,map_list_prod,
        List.map_map,List.map_map,List.map_map]
      conv_rhs => rhs; rw [← List.ofFn_get q,List.map_ofFn,List.prod_ofFn]
      simp only [Function.comp_def,rename_X]
      rfl
    have hf (w : List ((Fin k) × Fin (h+r))) :
        (w.map f).filterMap freePart = w ∧ (w.map f).filterMap edgePart = [] := by
      induction w <;> simp_all only [List.map_nil,List.map_cons,List.filterMap_cons,
        List.filterMap_nil,f,edgePart,freePart,Sum.getLeft?,Sum.getRight?,Option.map,and_self]
    have hg (w : List (Fin m × Fin (h+r))) :
        (w.map g).filterMap freePart = [] ∧ (w.map g).filterMap edgePart = w := by
      induction w <;> simp_all only [List.map_nil,List.map_cons,List.filterMap_cons,
        List.filterMap_nil,g,edgePart,freePart,Sum.getLeft?,Sum.getRight?,Option.map,and_self]
    rw [he,reduce_list,List.filterMap_append,List.filterMap_append,(hf l).1,(hf l).2,
      (hg q).1,(hg q).2,List.append_nil,List.nil_append]

theorem reduce_eq (ρ : Fin k → Fin (n+1)) (μ : Fin (n+1) → Lambda.Mom (h+r))
    (Q : EdgeJets m (Fin k) (h+r)) :
    reduce D G E hc hg hd hu had (Defect.Momentum.source ρ μ) t Q =
      shifted D hd hu ρ G hg E had hc Q μ t := by
  conv_lhs => rw [Q.as_sum,map_sum]
  rw [shifted]
  refine Finset.sum_congr rfl fun d _ => ?_
  have he : monomial d (1 : ℂ) = wordJet (shiftWord d).get (variablesOf (freeWord d)) := by
    rw [← edgeSymbol_eq,← differences_withEdges,← edgeLift_monomial,differences_lift]
  rw [show monomial d (Q.coeff d) = Q.coeff d • monomial d (1 : ℂ) by
    rw [← map_smul,smul_eq_mul,mul_one],he,map_smul,reduce_word]
  rfl

end Momentum
end HTProof.Pairing.Defect.Intrinsic
end
