module

public import HTProof.Fields.Wall.LetterForms
public import HTProof.Fields.IntrinsicWick
public import HTProof.Fields.MatchingFirstLetter

/-!
# Sums over the matchings of a list of letters

Layer F, for statement D13 of `SPEC.md`. The sums over graphs of statements D8 and D12 are sums over
the matchings of the letters of a tuple of words. Here they are written in one way for the graphs in
the bulk, on the wall and with vertices of both kinds, and for the value and the anomaly. The data
are

* the letters `x i`, with their vertices (`Placed`),
* the pairing of two letters, which may depend on their vertices, and the pairs of letters which are
  joined by an edge on the wall (`Contraction`),
* a function `V` of the graphs, with the signs of Wick's theorem (`GraphFunction`).

A matching gives a graph whose edges are the pairs, and the free letters are evaluated on the test
field (`graphTerm`). The sum over the matchings, with the signs of Wick's theorem and the powers of
`ℏ`, is `matchingSum`. Only the matchings with a free letter whose label is in a set `o` are
counted. The sum depends only on the list of the letters (`matchingSum_eq`), and `listSum` is the
sum for a list. It is linear in the function `V` (`listSum_sum`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing
open TensorProduct Koszul Subword MvPolynomial
open scoped Classical

variable {ν J σ R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ν → Bool} {H T k k' l l' m m' n : ℕ}

/-- **The contractions of letters**: the pairing of two letters, given by their vertices and labels,
and the pairs of letters which are joined by an edge on the wall. -/
structure Contraction (n : ℕ) (ν : Type) where
  coeff : Fin n → ν → Fin n → ν → ℂ
  onWall : Fin n → ν → Fin n → ν → Prop

/-- The pairing of two letters of a word. -/
def Contraction.pairing (C : Contraction n ν) (x : Fin l → Placed n ν H) (e : Edge l) : ℂ :=
  if (ofLex e).1 = (ofLex e).2 then 0 else C.coeff (x (ofLex e).1).vertex (x (ofLex e).1).label
    (x (ofLex e).2).vertex (x (ofLex e).2).label

section Terms

variable (φ : TestField odd H T σ J) (C : Contraction n ν) (V : GraphFunction n H T)

/-- **The value of a graph** whose edges join the letters `A e` and `B e`, where the letters `y i`
are evaluated on the test field. -/
def pairsTerm (A B : Fin m → Placed n ν H) (y : Fin k → Placed n ν H) : Grassmann σ :=
  ∑ j : Fin k → J, onMonomials (fun q => V m (fun e => (A e).vertex) (fun e => (B e).vertex)
    (Finset.univ.filter fun e => C.onWall (A e).vertex (A e).label (B e).vertex (B e).label)
      (monomialWord q) (φ.lettersForm y j)) (edgeJets (fun e => (A e).jet) fun e => (B e).jet) •
        φ.coefficient (fun i => (y i).label) j

variable (x : Fin l → Placed n ν H)

/-- The value of the graph with the edges `L e`, where the letters `f i` are evaluated on the test
field. -/
def graphTerm (L : Fin m → Edge l) (f : Fin k → Fin l) : Grassmann σ :=
  pairsTerm φ C V (fun e => x (ofLex (L e)).1) (fun e => x (ofLex (L e)).2) (x ∘ f)

/-- The value depends only on the lists of the pairs and of the free letters. -/
theorem graphTerm_congr {L : Fin m → Edge l} {L' : Fin m' → Edge l} {f : Fin k → Fin l}
    {f' : Fin k' → Fin l} (hL : List.ofFn L = List.ofFn L') (hf : List.ofFn f = List.ofFn f') :
    graphTerm φ C V x L f = graphTerm φ C V x L' f' := by
  have h1 : (⟨m, L⟩ : Σ m, Fin m → Edge l) = ⟨m', L'⟩ := List.ofFn_inj'.mp hL
  have h2 : (⟨k, f⟩ : Σ k, Fin k → Fin l) = ⟨k', f'⟩ := List.ofFn_inj'.mp hf
  cases h1
  cases h2
  rfl

variable {V}

theorem graphTerm_eq_zero {L : Fin m → Edge l} (h : ∀ E q b, V m
      (fun e => (x (ofLex (L e)).1).vertex) (fun e => (x (ofLex (L e)).2).vertex) E q b = 0)
    (f : Fin k → Fin l) : graphTerm φ C V x L f = 0 := by
  simp only [graphTerm, pairsTerm, h, onMonomials_eq, smul_zero, Finset.sum_const_zero, zero_smul]

/-- The value is zero if the test field vanishes on a free letter. -/
theorem graphTerm_zero (hV : V.Linear) (L : Fin m → Edge l) {f : Fin k → Fin l} (i : Fin k)
    (h : ∀ j, φ.fn (x (f i)).label j = 0) : graphTerm φ C V x L f = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 := φ.lettersForm_zero (x ∘ f) (i := i) (j := j) (h _)
  rw [onMonomials_eq, Finset.sum_eq_zero fun q _ => by
    rw [hV.zero (φ.lettersForm_test (x ∘ f) i.pos j) h1, smul_zero], zero_smul]

/-- The value is linear in the function of the graphs. -/
theorem graphTerm_sum {I : Type} (S : Finset I) (c : I → ℂ) {W : I → GraphFunction n H T}
    (hV : ∀ m s r E q {b}, IsTestData b → V m s r E q b = ∑ i ∈ S, c i * W i m s r E q b)
    (L : Fin m → Edge l) (f : Fin k → Fin l) (hk : 0 < k) :
    graphTerm φ C V x L f = ∑ i ∈ S, c i • graphTerm φ C (W i) x L f := by
  simp only [graphTerm, pairsTerm, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [onMonomials_eq, hV _ _ _ _ _ (φ.lettersForm_test (x ∘ f) hk j), smul_smul,
    ← Finset.sum_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm (c _)]
  rw [Finset.sum_comm]

/-- The value in terms of the sums over monomials of the library. -/
theorem graphTerm_label {V : GraphFunction (n+1) H T} (hV : V.Linear) (C : Contraction (n+1) ν)
    (x : Fin l → Placed (n+1) ν H) (p : Matching fun i => (x i).vertex)
    (hk : 0 < (unused p).card) : graphTerm φ C V x (label p) (freeLabel p) =
      onMonomials (fun q => ∑ j, V _ (graph p).src (graph p).tgt (Finset.univ.filter fun e =>
        C.onWall (x (ofLex (label p e)).1).vertex (x (ofLex (label p e)).1).label
          (x (ofLex (label p e)).2).vertex (x (ofLex (label p e)).2).label) (shiftWord q)
            (φ.remainderForm ((fun i => (x i).label) ∘ freeLabel p) j (freeOwner p) (freeWord q)) •
              φ.coefficient ((fun i => (x i).label) ∘ freeLabel p) j)
        (differences _ _ _ (arrange p (tensorJets fun i => (x i).jet))) := by
  have h1 {α M : Type} [AddCommGroup M] [Module ℂ M] (F : (Fin (unused p).card → J) → (α →₀ ℕ) → ℂ)
      (c : (Fin (unused p).card → J) → M) (P : MvPolynomial α ℂ) :
      onMonomials (fun q => ∑ j, F j q • c j) P = ∑ j, onMonomials (F j) P • c j := by
    simp only [onMonomials_eq, Finset.smul_sum, Finset.sum_smul, smul_assoc]
    exact Finset.sum_comm
  rw [h1, differences_arrange]
  exact Finset.sum_congr rfl fun j _ => congrArg (· • _)
    (φ.sum_monomials (x ∘ freeLabel p) hk j hV _ _ _ _).symm

end Terms

section Sums

variable (φ : TestField odd H T σ J) (C : Contraction (n+1) ν) (V : GraphFunction (n+1) H T)
  (o : ν → Prop) (ℏ b : R)

/-- **The term of a matching** of the letters `x i`, with the sign of Wick's theorem and the power
of `ℏ`. It is zero if there is no free letter whose label is in the set `o`. -/
def matchingTerm (x : Fin l → Placed (n+1) ν H) (p : Matching fun i => (x i).vertex) :
    Response σ R :=
  (if ∃ i, o (x (freeLabel p i)).label then
    wickFactor (oddPlaces odd fun i => (x i).label) (C.pairing x) p •
      graphTerm φ C V x (label p) (freeLabel p) else 0) ⊗ₜ[ℂ] (ℏ ^ loops (n+1) p.val.card * b)

/-- **The sum over the matchings** of the letters `x i`. -/
def matchingSum (x : Fin l → Placed (n+1) ν H) : Response σ R := ∑ p, matchingTerm φ C V o ℏ b x p

/-- The sum over the matchings of a list of letters. -/
def listSum (K : List (Placed (n+1) ν H)) : Response σ R := matchingSum φ C V o ℏ b K.get

/-- **The sum depends only on the list of the letters.** -/
theorem matchingSum_eq (x : Fin l → Placed (n+1) ν H) :
    matchingSum φ C V o ℏ b x = listSum φ C V o ℏ b (List.ofFn x) := by
  have h1 : (⟨l, x⟩ : Σ l, Fin l → Placed (n+1) ν H) =
      ⟨(List.ofFn x).length, (List.ofFn x).get⟩ := (List.equivSigmaTuple.right_inv ⟨l, x⟩).symm
  exact congrArg (fun p : Σ l, Fin l → Placed (n+1) ν H => matchingSum φ C V o ℏ b p.2) h1

theorem listSum_smul (z : ℂ) (K : List (Placed (n+1) ν H)) :
    listSum φ C V o ℏ (z • b) K = z • listSum φ C V o ℏ b K := by
  simp only [listSum, matchingSum, matchingTerm, Finset.smul_sum, mul_smul_comm, tmul_smul]

variable {V}

/-- **The sum is linear in the function of the graphs.** -/
theorem listSum_sum {I : Type} (S : Finset I) (c : I → ℂ) {W : I → GraphFunction (n+1) H T}
    (hV : ∀ m s r E q {b}, IsTestData b → V m s r E q b = ∑ i ∈ S, c i * W i m s r E q b)
    (K : List (Placed (n+1) ν H)) :
    listSum φ C V o ℏ b K = ∑ i ∈ S, c i • listSum φ C (W i) o ℏ b K := by
  simp only [listSum, matchingSum, matchingTerm, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [smul_tmul', ← sum_tmul]
  refine congrArg (· ⊗ₜ[ℂ] _) ?_
  split_ifs with h
  · obtain ⟨i, -⟩ := h
    simp only [graphTerm_sum φ C _ S c hV _ _ i.pos, Finset.smul_sum, smul_comm (c _)]
  · simp only [smul_zero, Finset.sum_const_zero]

theorem listSum_congr {W : GraphFunction (n+1) H T} (h : V.Agree W) (K : List (Placed (n+1) ν H)) :
    listSum φ C V o ℏ b K = listSum φ C W o ℏ b K := by
  refine (listSum_sum φ C o ℏ b Finset.univ (fun _ : Unit => 1) (W := fun _ => W)
    (fun m s r E q b hb => ?_) K).trans ?_
  · rw [h _ _ _ _ _ hb, Fintype.sum_unique, one_mul]
  · rw [Fintype.sum_unique, one_smul]

/-- **A letter which does not contribute.** The sum is zero, if one of the letters is not paired
with any other letter and the test field vanishes on it. -/
theorem listSum_eq_zero (hV : V.Linear) {K : List (Placed (n+1) ν H)} {x : Placed (n+1) ν H}
    (hx : x ∈ K) (h1 : ∀ v v' a, C.coeff v x.label v' a = 0 ∧ C.coeff v a v' x.label = 0)
    (h2 : ∀ j, φ.fn x.label j = 0) : listSum φ C V o ℏ b K = 0 := by
  obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hx
  refine Finset.sum_eq_zero fun p _ => ?_
  unfold matchingTerm
  by_cases hr : r ∈ unused p
  · obtain ⟨i, rfl⟩ := freeLabel_surj p hr
    rw [graphTerm_zero φ C _ hV _ i h2, smul_zero, ite_self, zero_tmul]
  · simp only [unused, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hr
    obtain ⟨e, he, hr⟩ := hr
    have h3 : C.pairing K.get e = 0 := by
      refine ite_eq_left_iff.mpr fun _ => ?_
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (h1 _ _ _).1
      · rw [Finset.mem_singleton] at hr
        subst hr
        exact (h1 _ _ _).2
    rw [wickFactor, Finset.prod_eq_zero he h3, mul_zero, zero_smul, ite_self, zero_tmul]

/-- **Other labels of the letters.** If the pairings and the components of the test field are the
same for the labels `f a` and `a`, the sums are the same. -/
theorem listSum_map {μ : Type} {odd' : μ → Bool} {Φ : TestField odd' H T σ J}
    {C' : Contraction (n+1) μ} (f : ν → μ) (h1 : ∀ a, odd' (f a) = odd a)
    (h2 : ∀ v a v' a', C'.coeff v (f a) v' (f a') = C.coeff v a v' a')
    (h3 : ∀ v a v' a', C'.onWall v (f a) v' (f a') ↔ C.onWall v a v' a')
    (h4 : ∀ a, Φ.fn (f a) = φ.fn a ∧ Φ.forms (f a) = φ.forms a ∧ Φ.params (f a) = φ.params a)
    (K : List (Placed (n+1) ν H)) :
    listSum Φ C' V (fun _ => True) ℏ b (K.map fun x => ⟨x.vertex, f x.label, x.jet⟩) =
      listSum φ C V (fun _ => True) ℏ b K := by
  let x (i : Fin K.length) : Placed (n+1) μ H :=
    ⟨(K.get i).vertex, f (K.get i).label, (K.get i).jet⟩
  have h5 : (K.map fun x => (⟨x.vertex, f x.label, x.jet⟩ : Placed (n+1) μ H)) = List.ofFn x := by
    conv_lhs => rw [← List.ofFn_get K, List.map_ofFn]
    rfl
  rw [h5, ← matchingSum_eq, listSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h6 : oddPlaces odd' (fun i => (x i).label) = oddPlaces odd fun i => (K.get i).label := by
    simp only [oddPlaces, x, h1]
  have h7 : C'.pairing x = C.pairing K.get := by
    funext e
    simp only [Contraction.pairing, x, h2]
  have h8 {m k : ℕ} (L : Fin m → Edge K.length) (r : Fin k → Fin K.length) :
      graphTerm Φ C' V x L r = graphTerm φ C V K.get L r := by
    have h9 (j : Fin k → J) : Φ.lettersForm (x ∘ r) j = φ.lettersForm (K.get ∘ r) j := by
      funext z
      simp only [TestField.lettersForm, TestField.differentials, Function.comp_apply, x, (h4 _).1,
        (h4 _).2.1]
    simp only [graphTerm, pairsTerm, h9, Function.comp_apply, x, h3, TestField.coefficient,
      (h4 _).2.1, (h4 _).2.2]
  change matchingTerm Φ C' V (fun _ => True) ℏ b x p =
    matchingTerm φ C V (fun _ => True) ℏ b K.get p
  unfold matchingTerm
  rw [h6, h7, h8]

end Sums

end HTProof.Pairing
end
