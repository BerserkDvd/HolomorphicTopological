module

public import HTProof.Fields.MatchingFirstLetter
public import HTProof.Fields.VariedLetters
public import HTProof.Fields.Wall.MatchingSums
public import HTProof.Fields.Wall.Sums
public import HTProof.Fields.Wall.WordLists

/-!
# The terms of a tuple of words as sums over matchings

Layer F, for statement D13 of `SPEC.md`. In the sums over graphs of statements D8 and D12 a tuple of
words contributes the sum over the matchings of its letters. For the graphs of a theory without
defect this is `tupleSum`, and for the graphs with vertices of both kinds it is
`Finite.mixedTuple`. Here both are written as the sum `listSum` over the matchings of the list of
the letters (`placed`), for the value and for the anomaly (`value_tupleSum`, `value_mixedTuple`).
The contractions are `PairingData.contraction` and `mixedContraction`, and the functions of graphs
are `TestIntegral.graphFunction` and `diagramFunction`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing
open Operator TensorProduct Koszul Subword MvPolynomial Graph
open Graph.Defect.Intrinsic (Diagram Series)
open scoped Classical

variable {ν J σ R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ν → Bool} {H T k l m n : ℕ}

/-! ### Theories without defect -/

section Pure

/-- The contractions of a theory without defect. -/
def Operator.PairingData.contraction (F : PairingData ν H T) : Contraction n ν :=
  ⟨fun _ a _ b => F.pair a b, fun _ _ _ _ => False⟩

variable (F : PairingData ν H T) (φ : TestField F.odd H T σ J) {w : ℕ → ℂ}
  {f : TestIntegral H T → ℂ}

/-- The value of the polynomial of a graph with at least two vertices. -/
theorem value_edgePolynomial {odd : ν → Bool} (φ : TestField odd H T σ J) (a : Fin k → ν)
    (v : Fin k → Fin (n+2)) (c : R) (G : Graph (n+2) m) (hg : G.Connected) (hk : 0 < k)
    (Q : EdgeJets m (Fin k) H) :
    w m • IntegralSum.value f (φ.edgePolynomial a v G c hk hg Q) =
      onMonomials (fun q => ∑ j, TestIntegral.graphFunction w f m G.src G.tgt ∅ (shiftWord q)
        (φ.remainderForm a j v (freeWord q)) • φ.coefficient a j) Q ⊗ₜ[ℂ] c := by
  have h1 : φ.edgePolynomial a v G c hk hg Q =
      onMonomials (fun q => φ.edgeWord a v c G hg hk (shiftWord q) (freeWord q)) Q := rfl
  rw [h1, onMonomials_eq, onMonomials_eq, map_sum, Finset.smul_sum, sum_tmul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, smul_comm, ← smul_tmul']
  refine congrArg _ ?_
  cases m with
  | zero =>
    simp only [TestIntegral.graphFunction, zero_smul, Finset.sum_const_zero, zero_tmul]
    exact (congrArg _ (map_zero _)).trans (smul_zero _)
  | succ m =>
    simp only [TestIntegral.graphFunction_edges w f hg (φ.remainder_test a _ hk v _),
      TestField.edgeWord, map_sum, IntegralSum.value_single, sum_tmul, Finset.smul_sum, smul_smul,
      smul_tmul']

/-- **The term of a matching** for a graph with at least two vertices. -/
theorem value_connectedTerm
    (hV : (TestIntegral.graphFunction w f : GraphFunction (n+2) H T).Linear) (ℏ : R)
    (x : Fin (n+2) → JetWord ν H) (u : Fin (n+2) → ℕ) (c : Fin (n+2) → R)
    (p : Matching fun i => (wordLetters x i).vertex) :
    w p.val.card • IntegralSum.value f (F.connectedTerm φ ℏ x u c p) =
      matchingTerm φ F.contraction (TestIntegral.graphFunction w f) (fun _ => True) ℏ
        (collect (JetWord.degree F.odd ∘ x) u c Finset.univ) (wordLetters x) p := by
  unfold PairingData.connectedTerm matchingTerm
  split_ifs with hp hk hk
  · rw [graphTerm_label φ hV _ (wordLetters x) p hp.2, map_smul, smul_comm, ← smul_tmul']
    have h1 : (Finset.univ.filter fun e => F.contraction.onWall
        (wordLetters x (ofLex (label p e)).1).vertex (wordLetters x (ofLex (label p e)).1).label
          (wordLetters x (ofLex (label p e)).2).vertex
            (wordLetters x (ofLex (label p e)).2).label) = ∅ := Finset.filter_false _
    rw [h1]
    exact congrArg _ (value_edgePolynomial φ _ _ _ _ hp.1 hp.2 _)
  · exact (hk ⟨⟨0, hp.2⟩, trivial⟩).elim
  · rw [graphTerm_eq_zero φ _ _ (TestIntegral.graphFunction_zero (G := graph p) fun hg =>
      hp ⟨hg, Fin.pos hk.choose⟩), map_zero, smul_zero, smul_zero, zero_tmul]
  · rw [map_zero, smul_zero, zero_tmul]

/-- **A single vertex.** There is one matching, and all letters are free. -/
theorem matchingSum_vertex {odd : ν → Bool} (φ : TestField odd H T σ J) (C : Contraction 1 ν)
    (V : GraphFunction 1 H T) (hl : 0 < l) (ℏ b : R) (x : Fin l → Placed 1 ν H) :
    matchingSum (n := 0) φ C V (fun _ => True) ℏ b x = (∑ j : Fin l → J,
      V 0 Fin.elim0 Fin.elim0 ∅ [] (φ.lettersForm x j) •
        φ.coefficient (fun i => (x i).label) j) ⊗ₜ[ℂ] b := by
  have h0 (p : Matching fun i => (x i).vertex) : p.val = ∅ :=
    Finset.eq_empty_of_forall_notMem fun e he => p.prop.separate e he (Subsingleton.elim _ _)
  have h1 : Unique (Matching fun i => (x i).vertex) :=
    ⟨⟨⟨∅, by simp, by simp, by simp⟩⟩, fun p => Subtype.ext ((h0 p).trans (h0 _).symm)⟩
  rw [matchingSum, Fintype.sum_unique, matchingTerm]
  generalize (default : Matching fun i => (x i).vertex) = p
  have h2 (i : Fin l) : i ∈ unused p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he =>
    (Finset.notMem_empty e (h0 p ▸ he)).elim⟩
  have h3 : signs (oddPlaces odd fun i => (x i).label) (grouped fun i => (x i).vertex)
      (grouped (rankOf p)) = 1 := by
    have h4 : grouped (rankOf p) = grouped fun i => (x i).vertex := by
      funext i j
      simp [grouped, rank_free p (h2 _), Subsingleton.elim (x i).vertex (x j).vertex]
    rw [h4]
    exact Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => by simp [Koszul.flip]
  have h4 : List.ofFn (label p) = List.ofFn (Fin.elim0 : Fin 0 → Edge l) :=
    List.eq_nil_iff_forall_not_mem.mpr fun e he => Finset.notMem_empty e
      (h0 p ▸ (mem_label p e).mp he)
  have h5 : List.ofFn (freeLabel p) = List.ofFn (id : Fin l → Fin l) :=
    List.Pairwise.eq_of_mem_iff (freeLabel_pairwise p) (List.pairwise_ofFn.mpr fun _ _ hij => hij)
      fun i => iff_of_true ((mem_freeLabel p i).mpr (h2 i)) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  rw [ite_eq_left ⟨⟨0, Finset.card_pos.mpr ⟨⟨0, hl⟩, h2 _⟩⟩, trivial⟩, wickFactor, h3, one_mul,
    Finset.prod_eq_one fun e he => (Finset.notMem_empty e (h0 p ▸ he)).elim, one_smul,
    graphTerm_congr φ C V x h4 h5, show loops (0+1) p.val.card = 0 by rw [h0]; rfl, pow_zero,
    one_mul]
  refine congrArg (· ⊗ₜ[ℂ] _) (Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_)
  have h6 (A B : Fin 0 → MvPolynomial (Fin H) ℂ) : edgeJets A B = monomial 0 (1 : ℂ) :=
    Finset.prod_of_isEmpty _
  have h7 : monomialWord (0 : Fin 0 × Fin H →₀ ℕ) = [] := by simp [monomialWord]
  have h8 (f : Fin 0 → Fin 1) : f = Fin.elim0 := funext fun e => e.elim0
  rw [h6, onMonomials_monomial, one_smul, h7, h8 fun e => (x _).vertex, h8 fun e => (x _).vertex,
    Finset.univ_eq_empty, Finset.filter_empty]
  rfl

/-- **The sum over the matchings of a tuple of words** of a theory without defect. -/
theorem value_tupleSum (hV : (TestIntegral.graphFunction w f : GraphFunction (n+1) H T).Linear)
    (ℏ : R) (b : Family ν H R) (e : Fin (n+1) → b.Index) :
    IntegralSum.value f (Defect.Intrinsic.Wall.tupleSum F φ ℏ b w e) =
      listSum φ F.contraction (TestIntegral.graphFunction w f) (fun _ => True) ℏ
        (collect (JetWord.degree F.odd ∘ b.word ∘ e) (b.parity ∘ e) (b.coeff ∘ e) Finset.univ)
          (placed fun v => (b.word (e v)).letters) := by
  cases n with
  | zero =>
    let x := b.word (e 0)
    let g (k : Fin x.len) : Placed 1 ν H := ⟨0, x.label k, x.jet k⟩
    have h1 : (placed fun v => (b.word (e v)).letters) = List.ofFn g := by
      rw [placed, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
        List.append_nil, JetWord.letters, List.map_ofFn]
      rfl
    have h2 : collect (JetWord.degree F.odd ∘ b.word ∘ e) (b.parity ∘ e) (b.coeff ∘ e)
        Finset.univ = b.coeff (e 0) := by
      rw [collect_cons, collect_nil]
      simp
    let P := tensorJets x.jet
    have h3 (j : Fin x.len → J) : TestIntegral.graphFunction (n := 0) w f 0 Fin.elim0 Fin.elim0 ∅ []
        (φ.lettersForm g j) = ∑ d ∈ P.support, P.coeff d * (w 0 *
          f (.vertex _ (φ.remainder_test x.label j x.pos (fun _ => 0) (monomialWord d)))) := by
      have h4 := φ.lettersForm_test g x.pos j
      rw [φ.lettersForm_sum] at h4 ⊢
      refine (hV 0 _ _ ∅ [] _ _ _ (fun d => φ.remainder_test _ j x.pos _ _) h4).trans ?_
      exact Finset.sum_congr rfl fun d _ => congrArg _ (dite_eq_left _)
    rw [h1, h2, ← matchingSum_eq, matchingSum_vertex φ _ _ x.pos, Defect.Intrinsic.Wall.tupleSum,
      map_smul]
    simp only [h3, TestField.vertexTerm, TestField.vertexWord, map_sum, map_smul,
      IntegralSum.value_single, Finset.sum_smul, sum_tmul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
    rw [smul_tmul', smul_tmul', smul_tmul', smul_smul, smul_smul, mul_left_comm, mul_assoc]
    rfl
  | succ n =>
    have h1 := ofFn_wordLetters (b.word ∘ e)
    rw [show (placed fun v => (b.word (e v)).letters) = _ from h1.symm, ← matchingSum_eq,
      Defect.Intrinsic.Wall.tupleSum, map_sum]
    exact Finset.sum_congr rfl fun p _ => (map_smul _ _ _).trans
      (value_connectedTerm F φ hV ℏ (b.word ∘ e) _ _ p)

end Pure

/-! ### Graphs with vertices of both kinds -/

namespace Defect.Intrinsic

variable {ι κ : Type} {h t r s : ℕ}

/-- **The contractions of the letters of the bulk and of the defect**, if `D` is the set of the
vertices on the defect. Two letters of the defect are paired only if both vertices are in `D`. -/
def mixedContraction (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (D : Finset (Fin n)) :
    Contraction n (ι ⊕ κ) where
  coeff v a v' a' := match a, a' with
    | .inl i, .inl j => G.pair i j
    | .inr i, .inr j => if v ∈ D ∧ v' ∈ D then A.pair i j else 0
    | _, _ => 0
  onWall v a v' a' := (v ∈ D ∧ v' ∈ D) ∧ a.isRight ∧ a'.isRight

/-- **The function `f` of the diagrams of the library as a function of graphs**, with the
orientation `χ`. It is zero for the graphs which are not connected, and if the vertices are not of
both kinds. -/
def diagramFunction (χ : Orientation) (f : Diagram h t r s → ℂ) (D : Finset (Fin (n+1))) :
    GraphFunction (n+1) (h+r) (t+s)
  | 0, _, _, _, _, _ => 0
  | m+1, u, v, E, q, b => if h : (∃ hne : ∀ e, u e ≠ v e, (⟨u, v, hne⟩ : Graph _ (m+1)).Connected ∧
        E ⊆ (⟨u, v, hne⟩ : Graph _ (m+1)).edgeSet D) ∧ (D.Nonempty ∧ Dᶜ.Nonempty) ∧
          IsTestData b then
      χ D ⟨u, v, h.1.choose⟩ E * f ⟨n+1, m, q.length, D, h.2.1.1, h.2.1.2, ⟨u, v, h.1.choose⟩,
        h.1.choose_spec.1, E, h.1.choose_spec.2, b, h.2.2, q.get⟩ else 0

variable {χ : Orientation} {f : Diagram h t r s → ℂ} {D : Finset (Fin (n+1))}

theorem diagramFunction_zero {B : Graph (n+1) m}
    (h : ¬(B.Connected ∧ D.Nonempty ∧ Dᶜ.Nonempty)) (E q b) :
    diagramFunction χ f D m B.src B.tgt E q b = 0 := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [diagramFunction, dite_eq_right]
    exact fun ⟨⟨_, h1, _⟩, h2, _⟩ => h ⟨h1, h2⟩

/-- The value of the polynomial of a graph with vertices of both kinds. -/
theorem eval_polynomial {odd : ν → Bool} (φ : TestField odd (h+r) (t+s) σ J) (hd : D.Nonempty)
    (hu : Dᶜ.Nonempty) (a : Fin k → ν) (v : Fin k → Fin (n+1)) (c : R) (B : Graph (n+1) m)
    (hg : B.Connected) (hk : 0 < k) (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D)
    (Q : EdgeJets m (Fin k) (h+r)) :
    χ D B E • Series.eval f (polynomial φ D hd hu a v c B hg hk E he Q) =
      onMonomials (fun q => ∑ j, diagramFunction χ f D m B.src B.tgt E (shiftWord q)
        (φ.remainderForm a j v (freeWord q)) • φ.coefficient a j) Q ⊗ₜ[ℂ] c := by
  rw [polynomial, onMonomials_eq, map_sum, Finset.smul_sum, sum_tmul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, smul_comm, ← smul_tmul']
  refine congrArg _ ?_
  cases m with
  | zero =>
    simp only [diagramFunction, zero_smul, Finset.sum_const_zero, zero_tmul]
    exact (congrArg _ (map_zero _)).trans (smul_zero _)
  | succ m =>
    have h2 : ∃ hne : ∀ e, B.src e ≠ B.tgt e, (⟨_, _, hne⟩ : Graph (n+1) (m+1)).Connected ∧
        E ⊆ (⟨_, _, hne⟩ : Graph (n+1) (m+1)).edgeSet D := ⟨B.src_ne_tgt, hg, he⟩
    simp only [diagramFunction, h2, hd, hu, φ.remainder_test a _ hk v _, and_self, dite_true,
      edgeWord, map_sum, sum_tmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Series.eval, Finsupp.lsum_single, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
      smul_tmul']

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

theorem mixedContraction_pairing (x : Fin l → Placed (n+1) (ι ⊕ κ) H) :
    (mixedContraction G A D).pairing x =
      pair G A D (fun i => (x i).vertex) fun i => (x i).label := by
  funext e
  unfold Contraction.pairing pair
  refine if_congr Iff.rfl rfl ?_
  dsimp only [mixedContraction, internal]
  rcases (x (ofLex e).1).label with a | a <;> rcases (x (ofLex e).2).label with a' | a'
  exacts [rfl, rfl, rfl, by dsimp only; congr]

variable (hV : (diagramFunction χ f D).Linear)
include hV

/-- **The term of a matching** for a graph with vertices of both kinds. -/
theorem eval_term (F : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J) (ℏ : R)
    (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r))
    (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (p : Matching fun i => (wordLetters x i).vertex) :
    Series.eval f (term D hd hu G A F χ ℏ x u c p) = matchingTerm F (mixedContraction G A D)
      (diagramFunction χ f D) (fun _ => True) ℏ
        (collect (JetWord.degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ)
          (wordLetters x) p := by
  unfold term matchingTerm
  rw [mixedContraction_pairing]
  split_ifs with hp hk hk
  · rw [graphTerm_label F hV _ (wordLetters x) p hp.2, map_smul, mul_comm, mul_smul, ← smul_tmul']
    exact congrArg _ (eval_polynomial F hd hu _ _ _ _ hp.1 hp.2 _ (allowed D _ _ p) _)
  · exact (hk ⟨⟨0, hp.2⟩, trivial⟩).elim
  · rw [graphTerm_eq_zero F _ _ (diagramFunction_zero (B := graph p) fun hg =>
      hp ⟨hg.1, Fin.pos hk.choose⟩), map_zero, smul_zero, zero_tmul]
  · rw [map_zero, zero_tmul]

/-- **The sum over the matchings of a tuple of words** of the bulk and of the defect. -/
theorem value_mixedTuple (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) (ℏ : R)
    (b : Family ι (h+r) R) (y : Family (Label ι κ r) h R) (e : Fin (n+1) → b.Index ⊕ y.Index)
    (hD : marked e = D) : Series.eval f (Finite.mixedTuple φ ψ ℏ b y χ e) =
      listSum (ambientTest G A φ ψ) (mixedContraction G A D) (diagramFunction χ f D)
        (fun _ => True) ℏ (collect (JetWord.degree (Sum.elim G.odd A.odd) ∘
          Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word) ∘ e) (Sum.elim b.parity y.parity ∘ e)
            (Sum.elim b.coeff y.coeff ∘ e) Finset.univ)
              (placed fun v =>
                (Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word) (e v)).letters) := by
  subst hD
  let x := Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word) ∘ e
  rw [show (placed fun v => (Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word) (e v)).letters) =
    _ from (ofFn_wordLetters x).symm, ← matchingSum_eq, matchingSum]
  unfold Finite.mixedTuple
  split_ifs with hd
  · rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => eval_term G A hV _ ℏ hd.1 hd.2 x _ _ p
  · rw [map_zero]
    refine (Finset.sum_eq_zero fun p _ => ?_).symm
    unfold matchingTerm
    rw [graphTerm_eq_zero _ _ _ (diagramFunction_zero (B := graph p) fun hg => hd hg.2), smul_zero,
      ite_self, zero_tmul]

end Defect.Intrinsic

end HTProof.Pairing
end
