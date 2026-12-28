module

public import HTProof.Universal.GraphPartialJet
public import HTProof.Universal.GraphQuotientAmplitude

/-!
# The polynomial insertion at an induced Laman subgraph

Layer U, statement U8(d). Split a word of shift derivatives in the
original edge order. The inner word selects the polynomial of U6.
A momentum variable acts on the test and on exterior shifts with the
oriented incidence signs. Only then restrict the test to the diagonal.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MvPolynomial

variable {n m H T k : ℕ} {ι : Type}

/-- Evaluate the momentum polynomial in a polynomial algebra. The last
vertex is the origin of the inner relative coordinates. -/
noncomputable def substituteI {N M : ℕ} (F : Graph N M) (T : ℕ)
    (q : List (Fin M × Fin H)) (u : Fin N × Fin H → MvPolynomial ι ℂ) :
    MvPolynomial ι ℂ :=
  match N, M, F, q, u with
  | r + 1, _s + 1, F, q, u =>
    aeval (fun i : Fin r × Fin H => u (i.1.castSucc, i.2)) (F.momentumPoly T q.get)
  | _, _, _, _, _ => 0

theorem eval_substituteI (F : Graph (n + 1) (m + 1)) (hg : F.Connected) (hl : F.Laman H T)
    (q : List (Fin (m + 1) × Fin H)) (u : Fin (n + 1) × Fin H → MvPolynomial ι ℂ) (x : ι → ℂ) :
    eval x (F.substituteI T q u) =
      F.I T (fun v a => eval x (u (v.castSucc, a))) 0 q.get := by
  obtain ⟨P, _, he⟩ := F.I_polynomial hg hl q.get
  rw [substituteI, F.momentumPoly_eq T _ he, he]
  let φ : MvPolynomial (Fin n × Fin H) ℂ →ₐ[ℂ] ℂ :=
    (aeval x).comp (aeval fun i => u (i.1.castSucc, i.2))
  have h := DFunLike.congr_fun (aeval_unique φ) P
  simpa only [φ, Function.comp_def, AlgHom.comp_apply, aeval_X, aeval_eq_eval] using h

variable (G : Graph n m) (C : Finset (Fin n))

/-- An original edge contributes to exactly one of the two ordered words. -/
noncomputable def splitLetter (p : Fin m × Fin H) :
    (Fin (G.edgeSet C).card × Fin H) ⊕ (Fin (G.edgeSet C)ᶜ.card × Fin H) :=
  if h : p.1 ∈ G.edgeSet C then Sum.inl ((G.innerEdge C).symm ⟨p.1, h⟩, p.2)
  else Sum.inr ((G.outerEdge C).symm ⟨p.1, Finset.mem_compl.mpr h⟩, p.2)

noncomputable def splitWord (q : Fin k → Fin m × Fin H) :=
  (List.ofFn q).map (G.splitLetter C)

noncomputable def innerWord (q : Fin k → Fin m × Fin H) :=
  (G.splitWord C q).filterMap Sum.getLeft?

noncomputable def outerWord (q : Fin k → Fin m × Fin H) :=
  (G.splitWord C q).filterMap Sum.getRight?

theorem splitWord_length (q : Fin k → Fin m × Fin H) :
    (G.innerWord C q).length + (G.outerWord C q).length = k := by
  have h {A B : Type} (l : List (A ⊕ B)) :
      (l.filterMap Sum.getLeft?).length + (l.filterMap Sum.getRight?).length = l.length := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      cases p <;> simp [List.filterMap_cons, Sum.getLeft?, Sum.getRight?] <;> omega
  rw [innerWord, outerWord, h, splitWord, List.length_map, List.length_ofFn]

abbrev InsertionVar (H : ℕ) := (Fin n × Fin H) ⊕ (Fin (G.edgeSet C)ᶜ.card × Fin H)

/-- The action of a momentum at v is the holomorphic derivative in x_v
plus the outgoing shift derivatives minus the incoming ones. -/
noncomputable def momentumOperator (i : Fin C.card × Fin H) :
    MvPolynomial (G.InsertionVar C H) ℂ :=
  let v := (innerVertex C i.1).val
  X (Sum.inl (v, i.2)) + ∑ j : Fin (G.edgeSet C)ᶜ.card,
    ((if G.src (G.outerEdge C j) = v then X (Sum.inr (j, i.2)) else 0) -
     (if G.tgt (G.outerEdge C j) = v then X (Sum.inr (j, i.2)) else 0))

theorem eval_momentumOperator (i : Fin C.card × Fin H) (x : G.InsertionVar C H → ℂ) :
    eval x (G.momentumOperator C i) =
      let v := (innerVertex C i.1).val
      x (Sum.inl (v, i.2)) + ∑ j : Fin (G.edgeSet C)ᶜ.card,
        ((if G.src (G.outerEdge C j) = v then x (Sum.inr (j, i.2)) else 0) -
         (if G.tgt (G.outerEdge C j) = v then x (Sum.inr (j, i.2)) else 0)) := by
  simp only [momentumOperator, map_add, map_sum, map_sub, apply_ite (eval x), map_zero, eval_X]

/-- The U6 symbol with the momentum substitution of U7 and U8(d). -/
noncomputable def insertionPoly (T : ℕ) (q : Fin k → Fin m × Fin H) :
    MvPolynomial (G.InsertionVar C H) ℂ :=
  (G.induced C).substituteI T (G.innerWord C q) (G.momentumOperator C)

section Expansion

variable {A B : Type}

private theorem prod_split {M : Type*} [CommMonoid M] (l : List (A ⊕ B)) (x : A → M) (y : B → M) :
    ((l.filterMap Sum.getLeft?).map x).prod * ((l.filterMap Sum.getRight?).map y).prod =
      (l.map (Sum.elim x y)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases i <;> simp only [List.filterMap_cons, Sum.getLeft?, Sum.getRight?,
      List.map_cons, List.prod_cons, Sum.elim_inl, Sum.elim_inr, ← ih] <;> ac_rfl

theorem splitWord_prod {M : Type*} [CommMonoid M]
    (q : Fin k → Fin m × Fin H) (x : Fin m × Fin H → M) :
    ((G.innerWord C q).map (fun i => x (G.innerEdge C i.1, i.2))).prod *
    ((G.outerWord C q).map (fun i => x (G.outerEdge C i.1, i.2))).prod = ∏ j, x (q j) := by
  rw [innerWord, outerWord, prod_split, splitWord, List.map_map]
  have h : Sum.elim (fun i => x (G.innerEdge C i.1, i.2)) (fun i => x (G.outerEdge C i.1, i.2))
      ∘ G.splitLetter C = x := by
    funext i
    unfold Function.comp splitLetter
    split <;> simp
  rw [h, List.map_ofFn, List.prod_ofFn]
  rfl

/-- The expansion into ordinary commuting derivative words, before adding
the exterior letters of the original coefficient. -/
structure OperatorWord (A B : Type) where
  coeff : ℂ
  positions : List A
  shifts : List B

noncomputable def expandOperator (P : MvPolynomial (A ⊕ B) ℂ) : List (OperatorWord A B) :=
  P.support.toList.map fun d =>
    let l := (Finsupp.toMultiset d).toList
    ⟨P.coeff d, l.filterMap Sum.getLeft?, l.filterMap Sum.getRight?⟩

noncomputable def OperatorWord.symbol (x : A → ℂ) (y : B → ℂ) (w : OperatorWord A B) :=
  w.coeff * ((w.positions.map x).prod * (w.shifts.map y).prod)

/-- Evaluation of the expanded operator recovers the substituted symbol,
with multiplicities even when several momentum variables hit the same shift. -/
theorem expandOperator_symbol (P : MvPolynomial (A ⊕ B) ℂ) (x : A → ℂ) (y : B → ℂ) :
    ((expandOperator P).map (OperatorWord.symbol x y)).sum = eval (Sum.elim x y) P := by
  classical
  unfold expandOperator
  rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  conv_rhs => rw [P.as_sum, map_sum]
  change (∑ d ∈ P.support, P.coeff d *
    ((((Finsupp.toMultiset d).toList.filterMap Sum.getLeft?).map x).prod *
     (((Finsupp.toMultiset d).toList.filterMap Sum.getRight?).map y).prod)) = _
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [prod_split, eval_monomial, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index pow_zero pow_add]

end Expansion

variable {a : Form (Fin n → Space H T) (PosDir n H T)}

/-- Apply a single monomial. Position derivatives precede restriction.
The shift derivatives join the original exterior word. -/
noncomputable def applyOperatorWord (ha : IsTestData a) (q : Fin k → Fin m × Fin H) (sign : ℂ)
    (w : OperatorWord (Fin n × Fin H) (Fin (G.edgeSet C)ᶜ.card × Fin H)) :
    InsertionTerm (Cᶜ.card + 1) (G.edgeSet C)ᶜ.card H T where
  coeff := sign * w.coeff
  test := partialJet (collapse C) w.positions a
  regular := ha.partialJet _ _
  order := (G.outerWord C q ++ w.shifts).length
  word := (G.outerWord C q ++ w.shifts).get

/-- The polynomial insertion at C, with an explicit orientation factor. -/
noncomputable def insertion (ha : IsTestData a) (q : Fin k → Fin m × Fin H) (sign : ℂ) :=
  (expandOperator (G.insertionPoly C T q)).map (G.applyOperatorWord C ha q sign)

end HTProof.Graph
