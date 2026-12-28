module

public import HTProof.Universal.GraphCollisionWords

/-!
# The two actions of a word on test data

Layer U, statement U8(d). Evaluating the mixed jet with the exterior
symbols already present gives an ordinary quotient moment. Evaluating
the quotient dual on the restored word uses the same exterior shifts.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory MvPolynomial

variable {n m s r a b H T k : ℕ}

section Variables

variable {ι : Type}

noncomputable def variablesOf (l : List ι) : MvPolynomial ι ℂ := (l.map X).prod

theorem variablesOf_monomial (l : List ι) :
    ∃ d : ι →₀ ℕ, variablesOf l = monomial d 1 ∧ (Finsupp.toMultiset d).toList.Perm l := by
  induction l with
  | nil => exact ⟨0, by simp [variablesOf, monomial_zero'], by simp⟩
  | cons i l ih =>
    obtain ⟨d, hd, h⟩ := ih
    refine ⟨Finsupp.single i 1 + d, ?_, ?_⟩
    · change X i * variablesOf l = _
      rw [hd, X, monomial_mul_monomial, one_mul]
    · rw [← Multiset.coe_eq_coe, Multiset.coe_toList, map_add,
        Finsupp.toMultiset_single, one_smul, Multiset.singleton_add]
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList] at h
      rw [h]
      rfl

theorem variablesOf_list (d : ι →₀ ℕ) :
    variablesOf (Finsupp.toMultiset d).toList = monomial d 1 := by
  obtain ⟨e, he, h⟩ := variablesOf_monomial (Finsupp.toMultiset d).toList
  rw [← Multiset.coe_eq_coe, Multiset.coe_toList, Multiset.coe_toList] at h
  classical
  have hh := congrArg Multiset.toFinsupp h
  simp only [Finsupp.toMultiset_toFinsupp] at hh
  rwa [hh] at he

theorem rename_variablesOf {κ : Type} (ρ : ι → κ) (l : List ι) :
    rename ρ (variablesOf l) = variablesOf (l.map ρ) := by
  induction l with
  | nil => simp [variablesOf]
  | cons i l ih =>
    change rename ρ (X i * variablesOf l) = X (ρ i) * variablesOf (l.map ρ)
    rw [map_mul, rename_X, ih]

end Variables

theorem testMoment_slot_append (G : Graph (r + 1) b) (E : Finset (Slot b H T))
    (w q : List (Fin b × Fin H)) (f : (Fin (r + 1) → Space H T) → ℂ) (t : Fin b → ℝ) :
    G.testMoment f (List.ofFn (slotWord E w.get) ++ q).get (realPart E) t =
      G.testMoment f (slotWord E (w ++ q).get) (realPart E) t := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  let Y := fun i : Fin b × Fin H => yCoord i.2 (G.lift.anchoredEdgeMap i.1 (x,t))
  have hp (l : List (Fin b × Fin H)) : (∏ i, Y (l.get i)) = (l.map Y).prod := by
    rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  have he : (∏ i, Y ((List.ofFn (slotWord E w.get) ++ q).get i)) =
      ∏ i, Y (slotWord E (w ++ q).get i) := by
    rw [hp, List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_apply, prod_slotWord E _ Y, hp, List.map_append,
      List.prod_append, mul_assoc]
  dsimp only [ysProd]
  dsimp only [Y] at he
  rw [he]

namespace Split

variable {F : Graph (n + 1) m} (S : F.Split s r a b)
  (R : Finset (Fin m × Fin T)) (t : Fin b → ℝ)
  {v : Fin (n + 1)} {f : (Fin (n + 1) → Space H T) → ℂ}

theorem mixedJet_variablesOf
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (l : List (Letters n b H)) :
    S.mixedJet R t f (variablesOf l) = S.wordAction R t f l := by
  obtain ⟨d, hd, h⟩ := variablesOf_monomial l
  rw [hd, mixedJet_monomial, S.wordAction_perm R t hf h]

theorem mixedJet_negShifts
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (q : Fin k → Fin b × Fin H) (l : List (Letters n b H)) :
    S.mixedJet R t f (negShifts n q * variablesOf l) =
      (-1 : ℂ) ^ (l.filterMap Sum.getRight?).length * S.outer.testMoment
        (S.restrictTest (wirtWord (l.filterMap Sum.getLeft?) f))
        (List.ofFn q ++ l.filterMap Sum.getRight?).get (S.outR R) t := by
  have hn : negShifts n q * variablesOf l =
      ((-1 : ℂ) ^ k) • variablesOf ((List.ofFn q).map Sum.inr ++ l) := by
    simp only [negShifts, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, variablesOf,
      List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn,
      Function.comp_apply, ← mul_assoc, Algebra.smul_def, map_pow, map_neg, map_one]
  have hs (w : List (Fin b × Fin H)) :
      ((w.map Sum.inr ++ l).filterMap Sum.getRight?) = w ++ l.filterMap Sum.getRight? ∧
      ((w.map Sum.inr ++ l).filterMap Sum.getLeft?) = l.filterMap Sum.getLeft? := by
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons, List.cons_append, List.filterMap_cons, Sum.getRight?,
        Sum.getLeft?, ih.1, ih.2]
      exact ⟨trivial,trivial⟩
  rw [hn, map_smul, S.mixedJet_variablesOf R t hf, wordAction]
  rw [(hs (List.ofFn q)).1, (hs (List.ofFn q)).2]
  simp only [List.length_append, List.length_ofFn,
    smul_eq_mul, pow_add, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem mixedJet_exterior
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (E : Finset (Slot b H T)) (hR : S.outR R = realPart E)
    (w : List (Fin b × Fin H)) (l : List (Letters n b H)) :
    S.mixedJet R t f (negShifts n (slotWord E w.get) * variablesOf l) =
      (-1 : ℂ) ^ (l.filterMap Sum.getRight?).length * S.outer.testMoment
        (S.restrictTest (wirtWord (l.filterMap Sum.getLeft?) f))
        (slotWord E (w ++ l.filterMap Sum.getRight?).get) (realPart E) t := by
  rw [S.mixedJet_negShifts R t hf, hR, testMoment_slot_append]

end Split

variable (G : Graph n m) (C : Finset (Fin n))
  {f : Form (Fin n → Space H T) (PosDir n H T)}

theorem wD_perm_word (a : Form (Fin n → Space H T) (PosDir n H T))
    {w w' : List (Fin m × Fin H)} (hp : w.Perm w') :
    G.wD a w.get = G.wD a w'.get := by
  unfold wD
  apply congrArg (fibreIntegral (n := n) (m := m) (H := H) (T := T))
  funext p
  let Y := fun i : Fin m × Fin H => -yCoord i.2 (G.edgeMap i.1 p)
  have he (u : List (Fin m × Fin H)) : (u.map Y).prod = ∏ j, Y (u.get j) := by
    rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  have hy := (hp.map Y).prod_eq
  rw [he, he] at hy
  dsimp only [Y] at hy
  rw [hy]

theorem quotientWord_perm (hf : IsTestData f) (q : Fin k → Fin m × Fin H)
    (τ : ↥((G.edgeSet C)ᶜ) → ℝ) {l l' : List (G.InsertionVar C H)} (h : l.Perm l') :
    G.quotientWord C f q τ l = G.quotientWord C f q τ l' := by
  have hj : partialJet (collapse C) (l.filterMap Sum.getLeft?) f =
      partialJet (collapse C) (l'.filterMap Sum.getLeft?) f := by
    funext x
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [positionWord_perm (show BoundedDerivs (Form.coeff I f) from ⟨hf.1 I, hf.2.1 I⟩)
      (h.filterMap Sum.getLeft?)]
  have hp := (h.filterMap Sum.getRight?).append_left (G.outerWord C q)
  rw [quotientWord, quotientWord, hj, (G.contract C).wD_perm_word _ hp]

theorem quotientDual_variablesOf (hf : IsTestData f) (q : Fin k → Fin m × Fin H)
    (τ : ↥((G.edgeSet C)ᶜ) → ℝ) (l : List (G.InsertionVar C H)) :
    G.quotientDual C f q τ (variablesOf l) = G.quotientWord C f q τ l := by
  obtain ⟨d, hd, h⟩ := variablesOf_monomial l
  rw [hd, quotientDual_monomial, one_mul, G.quotientWord_perm C hf q τ h]

end HTProof.Graph
