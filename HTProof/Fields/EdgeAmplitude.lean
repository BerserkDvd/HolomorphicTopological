module

public import HTProof.Universal.AmplitudeSum
public import HTProof.Fields.EdgeMonomial

/-!
# Evaluation of the exterior jets

Layer F, for D3. Keep the exterior shifts separate from the
surviving field jets. The limiting amplitude acts linearly on
their joint polynomial and accepts both words in any order.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph MvPolynomial
open scoped Classical

variable {m k n H T : ℕ}

def shiftVar (k : ℕ) (i : Fin m × Fin H) : EdgeJets m (Fin k) H := X (.inl i.1,i.2)

def freeVar (m : ℕ) (i : Fin k × Fin H) : EdgeJets m (Fin k) H := X (.inr i.1,i.2)

def edgeSymbol (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H)) : EdgeJets m (Fin k) H :=
  (l.map (freeVar m)).prod * (q.map (shiftVar k)).prod

theorem edgeSymbol_eq (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H)) :
    edgeSymbol q l = wordJet q.get (variablesOf l) := by
  unfold edgeSymbol wordJet variablesOf
  rw [map_list_prod,List.map_map]
  conv_lhs => rhs; rw [← List.ofFn_get q,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_def,shiftVar,rename_X]
  rfl

theorem edgeSymbol_powers (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H)) :
    ∃ p : Powers m k H, edgeSymbol q l = monomial p 1 ∧
      (shiftWord p).Perm q ∧ (freeWord p).Perm l := by
  let u : Fin m × Fin H → (Fin m ⊕ Fin k) × Fin H := fun i => (.inl i.1,i.2)
  let v : Fin k × Fin H → (Fin m ⊕ Fin k) × Fin H := fun i => (.inr i.1,i.2)
  have hu : Function.Injective u := by rintro ⟨a,b⟩ ⟨c,d⟩; simp [u]
  have hv : Function.Injective v := by rintro ⟨a,b⟩ ⟨c,d⟩; simp [v]
  obtain ⟨p,hp,h⟩ := variablesOf_monomial (l.map v ++ q.map u)
  refine ⟨p,?_,?_,?_⟩
  · rw [← hp,variablesOf,List.map_append,List.prod_append,List.map_map,List.map_map]
    rfl
  · rw [← Multiset.coe_eq_coe,shiftWord,Multiset.coe_toList]
    rw [← Multiset.coe_eq_coe,Multiset.coe_toList,← Multiset.coe_add] at h
    refine Multiset.ext.mpr fun i => ?_
    rw [Finsupp.count_toMultiset,Finsupp.equivFunOnFinite_symm_apply_apply]
    change p (u i) = _
    rw [← Finsupp.count_toMultiset,h,Multiset.count_add,← Multiset.map_coe,
      ← Multiset.map_coe,Multiset.count_map_eq_count' u _ hu,Multiset.count_eq_zero.mpr
        (show u i ∉ (l : Multiset _).map v by simp [u,v]),zero_add]
  · rw [← Multiset.coe_eq_coe,freeWord,Multiset.coe_toList]
    rw [← Multiset.coe_eq_coe,Multiset.coe_toList,← Multiset.coe_add] at h
    refine Multiset.ext.mpr fun i => ?_
    rw [Finsupp.count_toMultiset,Finsupp.equivFunOnFinite_symm_apply_apply]
    change p (v i) = _
    rw [← Finsupp.count_toMultiset,h,Multiset.count_add,← Multiset.map_coe,
      ← Multiset.map_coe,Multiset.count_map_eq_count' v _ hv,Multiset.count_eq_zero.mpr
        (show v i ∉ (q : Multiset _).map u by simp [u,v]),add_zero]

variable (G : Graph n m) (ρ : Fin k → Fin n) (a : TestForm k H T) (L : ℝ)

def edgeValue : Module.Dual ℂ (EdgeJets m (Fin k) H) :=
  (basisMonomials _ ℂ).constr ℂ fun p =>
    G.WL (partialJet ρ (freeWord p) a) (shiftWord p).get L

theorem edgeValue_monomial (p : Powers m k H) :
    edgeValue G ρ a L (monomial p 1) =
      G.WL (partialJet ρ (freeWord p) a) (shiftWord p).get L :=
  Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ p

theorem edgeValue_symbol (ha : IsTestData a)
    (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H)) :
    edgeValue G ρ a L (edgeSymbol q l) = G.WL (partialJet ρ l a) q.get L := by
  obtain ⟨p,hp,hq,hl⟩ := edgeSymbol_powers q l
  rw [hp,edgeValue_monomial,partialJet_perm ha hl,G.WL_perm_word _ hq]

end HTProof.Pairing
end
