module

public import HTProof.Analysis.ListRemovals
public import HTProof.Fields.MatchingFirstLetter
public import HTProof.Fields.Wall.MatchingSums
public import HTProof.Universal.Wall.GraphFunctions

/-!
# The first letter is a source

Layer F, for statement D13 of `SPEC.md`. In a sum over the matchings of a list of letters let the
first letter be a source: it is the only letter at the first vertex, it has no derivatives, and the
test field vanishes on it. Then it is paired in all matchings which contribute. The graph is the
graph of the matching of the other letters with a leaf, and for a function of graphs which obeys the
rule for a leaf (`GraphFunction.LeafRule`) one gets a sum over the letters which can be paired with
the source, and over the matchings of the letters without these two (`listSum_first`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open TensorProduct Koszul Subword MvPolynomial Graph
open scoped Classical

variable {ν J σ R : Type} [LinearOrder σ] {odd : ν → Bool} {H T n n' k l m : ℕ}

/-! ### The matchings and their signs -/

section Matchings

/-- The same pairs of letters, if the letters have other vertices. -/
def sameMatching {w : Fin l → Fin n} {w' : Fin l → Fin n'} (h : ∀ i j, w i = w j ↔ w' i = w' j) :
    Matching w ≃ Matching w' where
  toFun p := ⟨p.val, p.prop.ordered, fun e he h' => p.prop.separate e he ((h _ _).mpr h'),
    p.prop.unique⟩
  invFun p := ⟨p.val, p.prop.ordered, fun e he h' => p.prop.separate e he ((h _ _).mp h'),
    p.prop.unique⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem signs_insert {s : Finset (Fin (l+1))} {a b : Order (l+1)}
    (h : ∀ i ∈ s, i ≠ 0 → (a 0 i ↔ b 0 i)) : signs (insert 0 s) a b = signs s a b := by
  by_cases h0 : (0 : Fin (l+1)) ∈ s
  · rw [Finset.insert_eq_of_mem h0]
  · rw [signs, signs, Finset.prod_insert h0, Finset.prod_insert h0,
      ite_eq_right (lt_irrefl _), one_mul, Finset.prod_eq_one fun i hi => ?_, one_mul]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_insert h0, ite_eq_right (Fin.not_lt_zero _), one_mul]
    · have h1 : i ≠ 0 := fun h => h0 (h ▸ hi)
      rw [Koszul.flip, ite_eq_left (h i hi h1), ite_self]

variable {w : Fin (k+2) → Fin (n+1)} {i : Fin (k+1)}
  (hf : NewPair w (skipPair i) (toLex (0, i.succ))) (q : Matching (w ∘ skipPair i))

include hf in
/-- **The Wick factor if the first letter is paired** with an even letter `i`, and if the vertex of
the first letter is the first vertex. -/
theorem wickFactor_first (h0 : ∀ j ≠ 0, w 0 < w j) {s : Finset (Fin (k+2))} (hs : i.succ ∉ s)
    (η : Edge (k+2) → ℂ) : wickFactor s η (hf.add q) = η (toLex (0, i.succ)) *
      wickFactor (Finset.univ.filter fun j => skipPair i j ∈ s)
        (fun e => η (embedEdge (skipPair i) e)) q := by
  let s' : Finset (Fin k) := Finset.univ.filter fun j => skipPair i j ∈ s
  have h1 : insert 0 s = insert 0 (s'.map (skipPair i).toEmbedding) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_map, s', Finset.mem_filter, Finset.mem_univ, true_and]
    refine or_congr_right' fun hj => ⟨fun h => ?_, ?_⟩
    · by_contra hn
      rcases Finset.mem_insert.mp (skipPair_new (j := i) j fun j' hj' =>
        hn ⟨j', by rwa [hj'], hj'⟩) with h3 | h3
      · exact hj h3
      · exact hs ((show j = i.succ from Finset.mem_singleton.mp h3) ▸ h)
    · rintro ⟨j', h, rfl⟩
      exact h
  have h2 (j : Fin (k+2)) (hj : j ≠ 0) (hj' : j ≠ i.succ) :
      grouped w 0 j ↔ grouped (rankOf (hf.add q)) 0 j := by
    refine iff_of_true (.inl (h0 j hj)) (.inl ?_)
    have h3 := (rank_first hf q 0).mpr (by simp [ends])
    have h4 := (rank_first hf q j).not.mpr (by simp [ends, hj, hj'])
    rw [Fin.lt_def]
    omega
  have h3 : signs s (grouped w) (grouped (rankOf (hf.add q))) =
      signs s' (grouped (w ∘ skipPair i)) (grouped (rankOf q)) := by
    rw [← signs_insert fun j hj hj' => h2 j hj' fun h => hs (h ▸ hj), h1, signs_insert,
      (hf.contains_add q).signs_eq]
    intro j hj hj'
    refine h2 j hj' ?_
    rintro rfl
    obtain ⟨j', -, h⟩ := Finset.mem_map.mp hj
    exact Fin.succAbove_ne i j' (Fin.succ_injective _ h)
  rw [wickFactor, wickFactor, h3, NewPair.add_val, Finset.prod_insert (hf.notMem q)]
  rw [show (extend (skipPair i) q).val = q.val.map (embedEdge (skipPair i)).toEmbedding from rfl,
    Finset.prod_map]
  exact mul_left_comm _ _ _

end Matchings

/-! ### The value of the graph with a leaf -/

section Leaf

/-- The same letter, if there is a new first vertex. -/
def Placed.next (x : Placed n ν H) : Placed (n+1) ν H := ⟨x.vertex.succ, x.label, x.jet⟩

/-- **A source and other letters.** The source has the label `s` and is at the first vertex. -/
def withFirst (s : ν) (x : Fin k → Placed (n+1) ν H) : Fin (k+1) → Placed (n+2) ν H :=
  Fin.cons ⟨0, s, 1⟩ fun i => (x i).next

/-- The contractions of the letters which are not at the first vertex. -/
def Contraction.tail (C : Contraction (n+1) ν) : Contraction n ν :=
  ⟨fun v a v' a' => C.coeff v.succ a v'.succ a', fun v a v' a' => C.onWall v.succ a v'.succ a'⟩

/-- The test form of letters which are not at the first vertex. -/
theorem TestField.lettersForm_next (φ : TestField odd H T σ J) (x : Fin k → Placed n ν H)
    (j : Fin k → J) : φ.lettersForm (fun i => (x i).next) j = leafForm (φ.lettersForm x j) := by
  funext y
  have h1 (w : Fin k → Fin n) : partialPull (H := H) (T := T) (Fin.succ ∘ w) =
      (Grassmann.ext leafDir).comp (partialPull w) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun i => ?_)
    rw [Pi.basisFun_apply]
    change partialPull _ (Grassmann.θ i) = Grassmann.ext _ (partialPull w (Grassmann.θ i))
    rw [partialPull_θ, partialPull_θ, Grassmann.ext_θ leafDir.injective]
    rfl
  exact (congrArg (_ • ·) (AlgHom.congr_fun (h1 fun i => (x i).vertex) _)).trans
    (map_smul (Grassmann.ext leafDir) _ _).symm

/-- **A new edge.** Let `F'` be a function for a graph with one more edge, the first one. If `F'` is
`z F` without derivatives on the new edge and zero with derivatives on it, a polynomial `P` on the
new edge contributes by its constant term. -/
theorem onMonomials_first {F' : List (Fin (m+1) × Fin H) → ℂ} {F : List (Fin m × Fin H) → ℂ} {z : ℂ}
    (h : ∀ (d : List (Fin H)) (q : List (Fin m × Fin H)) {q'}, q'.Perm (d.map (Prod.mk 0) ++
      q.map (Prod.map Fin.succ id)) → F' q' = if d = [] then z * F q else 0)
    (P : MvPolynomial (Fin H) ℂ) (Q : Jets (Fin m) H) :
    onMonomials (fun q => F' (monomialWord q))
        (aeval (fun b => -(X (0, b) : Jets (Fin (m+1)) H)) P * rename (Prod.map Fin.succ id) Q) =
      z * constantCoeff P * onMonomials (fun q => F (monomialWord q)) Q := by
  let P' : MvPolynomial (Fin H) ℂ := aeval (fun b => -X b) P
  have h1 : aeval (fun b => -(X (0, b) : Jets (Fin (m+1)) H)) P = rename (Prod.mk 0) P' := by
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [map_neg, rename_X]
  have h2 : constantCoeff P' = constantCoeff P := by
    refine RingHom.congr_fun (f := constantCoeff.comp (aeval (R := ℂ) fun b =>
      -(X b : MvPolynomial (Fin H) ℂ)).toRingHom) (g := constantCoeff) (ringHom_ext ?_ ?_) P
    · intro c
      simp
    · intro b
      simp
  have h3 (d : Fin H →₀ ℕ) (q : Fin m × Fin H →₀ ℕ) : (monomialWord (d.mapDomain (Prod.mk 0) +
      q.mapDomain (Prod.map Fin.succ id))).Perm ((monomialWord d).map (Prod.mk 0) ++
        (monomialWord q).map (Prod.map Fin.succ id)) :=
    (monomialWord_add _ _).trans ((monomialWord_map _ d).append (monomialWord_map _ q))
  rw [h1, onMonomials_mul, ← h2]
  simp only [h _ _ (h3 _ _), monomialWord_eq_nil]
  rw [onMonomials_eq, Finset.sum_eq_single 0]
  · simp only [ite_true, constantCoeff_eq, onMonomials_eq, Finset.mul_sum, smul_eq_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  · intro d _ hd
    simp only [ite_eq_right hd, onMonomials_eq, smul_zero, Finset.sum_const_zero]
  · intro h0
    rw [MvPolynomial.notMem_support_iff.mp h0, zero_smul]

variable [Fintype σ] [Fintype J] {Φ : TestField odd H T σ J} {C : Contraction (n+2) ν} {s : ν}
  (hs : ∀ v a, ¬C.onWall 0 s v a) {V' : GraphFunction (n+2) H T} {z : ℂ}
  (x : Fin (k+1) → Placed (n+1) ν H)

include hs in
/-- **The value of the graph with a leaf.** The source is paired with the letter `i`. -/
theorem graphTerm_first {V : GraphFunction (n+1) H T} (i : Fin (k+1))
    (hV : V'.LeafRule V (x i).vertex z) {k' : ℕ} (hk : 0 < k') (L : Fin m → Edge k)
    (f : Fin k' → Fin k) : graphTerm Φ C V' (withFirst s x)
        (Fin.cons (toLex (0, i.succ)) fun e => embedEdge (skipPair i) (L e)) (skipPair i ∘ f) =
      (z * constantCoeff (x i).jet) • graphTerm Φ C.tail V (x ∘ i.succAbove) L f := by
  let y := withFirst s x
  let L' : Fin (m+1) → Edge (k+2) :=
    Fin.cons (toLex (0, i.succ)) fun e => embedEdge (skipPair i) (L e)
  have h1 : (fun e => (y (ofLex (L' e)).1).vertex) =
      Fin.cons 0 (Fin.succ ∘ fun e => (x (i.succAbove (ofLex (L e)).1)).vertex) :=
    funext (Fin.cases rfl fun e => rfl)
  have h2 : (fun e => (y (ofLex (L' e)).2).vertex) = Fin.cons (x i).vertex.succ
      (Fin.succ ∘ fun e => (x (i.succAbove (ofLex (L e)).2)).vertex) :=
    funext (Fin.cases rfl fun e => rfl)
  have h3 : (Finset.univ.filter fun e => C.onWall (y (ofLex (L' e)).1).vertex
      (y (ofLex (L' e)).1).label (y (ofLex (L' e)).2).vertex (y (ofLex (L' e)).2).label) =
        (Finset.univ.filter fun e => C.tail.onWall (x (i.succAbove (ofLex (L e)).1)).vertex
          (x (i.succAbove (ofLex (L e)).1)).label (x (i.succAbove (ofLex (L e)).2)).vertex
            (x (i.succAbove (ofLex (L e)).2)).label).map (Fin.succEmb m) := by
    ext e
    refine Fin.cases ?_ (fun e => ?_) e
    · refine iff_of_false (fun h => hs _ _ (Finset.mem_filter.mp h).2) fun h => ?_
      obtain ⟨e, -, he⟩ := Finset.mem_map.mp h
      exact Fin.succ_ne_zero e he
    · refine Iff.trans ?_ (Finset.mem_map' (Fin.succEmb m)).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl
  have h4 : edgeJets (fun e => (y (ofLex (L' e)).1).jet) (fun e => (y (ofLex (L' e)).2).jet) =
      aeval (fun b => -(X (0, b) : Jets (Fin (m+1)) H)) (x i).jet * rename (Prod.map Fin.succ id)
        (edgeJets (fun e => (x (i.succAbove (ofLex (L e)).1)).jet)
          fun e => (x (i.succAbove (ofLex (L e)).2)).jet) := by
    rw [edgeJets, Fin.prod_univ_succ, edgeJets, map_prod]
    refine congrArg₂ (· * ·) ((congrArg (· * _) (map_one _)).trans (one_mul _))
      (Finset.prod_congr rfl fun e _ => ?_)
    rw [map_mul, rename_rename]
    refine congrArg₂ (· * ·) rfl ?_
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [map_neg, rename_X]
    rfl
  rw [graphTerm, graphTerm, pairsTerm, pairsTerm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => (congrArg (· • _) ?_).trans (smul_smul _ _ _).symm
  change onMonomials (fun q => V' _ (fun e => (y (ofLex (L' e)).1).vertex)
    (fun e => (y (ofLex (L' e)).2).vertex) (Finset.univ.filter fun e => C.onWall
      (y (ofLex (L' e)).1).vertex (y (ofLex (L' e)).1).label (y (ofLex (L' e)).2).vertex
        (y (ofLex (L' e)).2).label) (monomialWord q) (Φ.lettersForm
          (fun r => (x (i.succAbove (f r))).next) j)) (edgeJets (fun e => (y (ofLex (L' e)).1).jet)
            fun e => (y (ofLex (L' e)).2).jet) = _
  rw [h1, h2, h3, h4, Φ.lettersForm_next]
  exact onMonomials_first (fun d q => fun hq =>
    hV _ _ _ _ d q hq (Φ.lettersForm_test _ hk j)) _ _

/-! ### The sum over the matchings -/

variable [Ring R] [Algebra ℂ R] (o : ν → Prop) (ℏ b : R)

/-- The matchings of the letters without the source and the letter `i`. -/
def withoutFirst (i : Fin (k+1)) : Matching ((fun r => (withFirst s x r).vertex) ∘ skipPair i) ≃
    Matching fun r => ((x ∘ i.succAbove) r).vertex := sameMatching fun _ _ => Fin.succ_inj

include hs in
/-- The term of a matching in which the source is paired with the letter `i`. -/
theorem matchingTerm_first {V : GraphFunction (n+1) H T} (i : Fin (k+1))
    (hi : C.coeff 0 s (x i).vertex.succ (x i).label ≠ 0 → odd (x i).label = false ∧
      V'.LeafRule V (x i).vertex z)
    (hne : (fun r => (withFirst s x r).vertex) 0 ≠ (fun r => (withFirst s x r).vertex) i.succ)
    (q : Matching ((fun r => (withFirst s x r).vertex) ∘ skipPair i)) :
    matchingTerm Φ C V' o ℏ b (withFirst s x) ((firstPair hne).add q) =
      (C.coeff 0 s (x i).vertex.succ (x i).label * (z * constantCoeff (x i).jet)) •
        matchingTerm Φ C.tail V o ℏ b (x ∘ i.succAbove) (withoutFirst x i q) := by
  have h2 : C.pairing (withFirst s x) (toLex (0, i.succ)) =
      C.coeff 0 s (x i).vertex.succ (x i).label := ite_eq_right (Fin.succ_ne_zero _).symm
  by_cases hp : C.coeff 0 s (x i).vertex.succ (x i).label = 0
  · rw [hp, zero_mul, zero_smul, matchingTerm, wickFactor, Finset.prod_eq_zero
      (show toLex (0, i.succ) ∈ ((firstPair hne).add q).val from Finset.mem_insert_self _ _)
        (h2.trans hp), mul_zero, zero_smul, ite_self, zero_tmul]
  obtain ⟨h3, h4⟩ := hi hp
  have h5 : wickFactor (oddPlaces odd fun r => (withFirst s x r).label)
      (C.pairing (withFirst s x)) ((firstPair hne).add q) =
        C.coeff 0 s (x i).vertex.succ (x i).label * wickFactor (oddPlaces odd fun r =>
          ((x ∘ i.succAbove) r).label) (C.tail.pairing (x ∘ i.succAbove)) (withoutFirst x i q) := by
    rw [wickFactor_first (firstPair hne) q (fun j hj => ?_) fun h => ?_, h2]
    · refine congrArg (_ * ·) (congrArg₂ (· * ·) (congrArg₂ (fun s a => signs s a _) ?_ ?_)
        (Finset.prod_congr rfl fun e _ => if_congr (skipPair i).injective.eq_iff rfl rfl))
      · ext j
        simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      · funext a b
        exact propext (or_congr Fin.succ_lt_succ_iff (and_congr Fin.succ_inj Iff.rfl))
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hj
      exact Fin.succ_pos _
    · exact Bool.false_ne_true (h3.symm.trans (Finset.mem_filter.mp h).2)
  have h6 : loops (n+1+1) ((firstPair hne).add q).val.card = loops (n+1) q.val.card := by
    rw [NewPair.add_card, loops, loops]
    omega
  have h7 : List.ofFn (freeLabel ((firstPair hne).add q)) =
      List.ofFn (skipPair i ∘ freeLabel q) := by
    rw [freeLabel_add q (firstPair hne) skipPair_new, List.map_ofFn]
  have h8 {k : ℕ} (f : Fin k → Fin _) : (∃ r, o (withFirst s x (f r)).label) ↔
      ∃ a ∈ List.ofFn f, o (withFirst s x a).label := by simp [List.mem_ofFn]
  unfold matchingTerm
  rw [h5, h6, smul_tmul', graphTerm_congr Φ C V' _ (L' := Fin.cons (toLex (0, i.succ))
    fun e => embedEdge (skipPair i) (label q e)) (by
      rw [label_add q (firstPair hne) firstPair_lt, List.ofFn_succ, List.map_ofFn]; rfl) h7]
  refine congrArg₂ (· ⊗ₜ[ℂ] ·) ?_ rfl
  rw [smul_ite, smul_zero]
  split_ifs with h9 h10 h10
  · have hk : 0 < (unused q).card := Fin.pos h10.choose
    rw [graphTerm_first hs x i h4 hk, smul_smul, smul_smul]
    exact congrArg₂ (· • ·) (by ring) rfl
  · exact (h10 ((h8 _).mpr (h7 ▸ (h8 _).mp h9))).elim
  · exact (h9 ((h8 _).mpr (h7 ▸ (h8 _).mp h10))).elim
  · rfl

variable (hV' : V'.Linear) (hF : ∀ j, Φ.fn s j = 0)
include hs hV' hF

/-- **The first letter is a source.** The sum over the matchings is the sum over the letters `i`
which can be paired with it, and over the matchings of the other letters. -/
theorem matchingSum_first {V : Fin (k+1) → GraphFunction (n+1) H T}
    (hi : ∀ i, C.coeff 0 s (x i).vertex.succ (x i).label ≠ 0 → odd (x i).label = false ∧
      V'.LeafRule (V i) (x i).vertex z) :
    matchingSum Φ C V' o ℏ b (withFirst s x) = ∑ i, (C.coeff 0 s (x i).vertex.succ (x i).label *
      (z * constantCoeff (x i).jet)) • matchingSum Φ C.tail (V i) o ℏ b (x ∘ i.succAbove) := by
  have hne (i : Fin (k+1)) : (fun r => (withFirst s x r).vertex) 0 ≠
    (fun r => (withFirst s x r).vertex) i.succ := (Fin.succ_ne_zero _).symm
  rw [matchingSum, sum_matchings, Finset.sum_eq_zero fun q _ => ?_, zero_add]
  · rw [← (Equiv.subtypeUnivEquiv hne).sum_comp fun i => (C.coeff 0 s (x i).vertex.succ
      (x i).label * (z * constantCoeff (x i).jet)) • matchingSum Φ C.tail (V i) o ℏ b
        (x ∘ i.succAbove)]
    refine Finset.sum_congr rfl fun ⟨i, hi'⟩ _ => ?_
    change _ = _ • matchingSum Φ C.tail (V i) o ℏ b (x ∘ i.succAbove)
    rw [matchingSum, Finset.smul_sum]
    exact Fintype.sum_equiv (withoutFirst x i) _ _ (matchingTerm_first hs x o ℏ b i (hi i) hi')
  · -- the source is free
    obtain ⟨i, hi⟩ := freeLabel_surj (extend (Fin.succOrderEmb (k+1)) q)
      (extend_unused_new _ q fun j hj => Fin.succ_ne_zero j hj)
    rw [matchingTerm, graphTerm_zero Φ C _ hV' _ i (hi ▸ hF), smul_zero, ite_self, zero_tmul]

/-- **The first letter of a list is a source.** The function `V x` is for the graphs with one more
leaf at the vertex of the letter `x`. -/
theorem listSum_first {V : Placed (n+1) ν H → GraphFunction (n+1) H T}
    {K : List (Placed (n+1) ν H)} (hi : ∀ x ∈ K, C.coeff 0 s x.vertex.succ x.label ≠ 0 →
      odd x.label = false ∧ V'.LeafRule (V x) x.vertex z) :
    listSum Φ C V' o ℏ b (⟨0, s, 1⟩ :: K.map Placed.next) = removalSum (fun x K' =>
      (C.coeff 0 s x.vertex.succ x.label * (z * constantCoeff x.jet)) •
        listSum Φ C.tail (V x) o ℏ b K') K := by
  have h1 {k : ℕ} (x : Fin k → Placed (n+1) ν H) :
      List.ofFn (withFirst s x) = ⟨0, s, 1⟩ :: (List.ofFn x).map Placed.next := by
    rw [withFirst, List.ofFn_cons, List.map_ofFn]
    rfl
  cases K with
  | nil =>
    refine (congrArg _ (h1 Fin.elim0).symm).trans (.trans (matchingSum_eq _ _ _ _ _ _ _).symm
      (Finset.sum_eq_zero fun p _ => ?_))
    obtain ⟨i, hi⟩ := freeLabel_surj p (Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin 1),
      fun e he => ((p.prop.ordered e he).ne (Subsingleton.elim (α := Fin 1) _ _)).elim⟩)
    rw [matchingTerm, graphTerm_zero Φ C _ hV' _ i (hi ▸ hF), smul_zero, ite_self, zero_tmul]
  | cons y K =>
    let x : Fin (K.length+1) → Placed (n+1) ν H := (y :: K).get
    have h2 : List.ofFn x = y :: K := List.ofFn_get (y :: K)
    have h3 (i : Fin (K.length+1)) : List.ofFn (x ∘ i.succAbove) = (y :: K).eraseIdx i := by
      rw [← h2]
      refine List.ext_getElem ?_ fun j h1 h2 => ?_
      · rw [List.length_ofFn, List.length_eraseIdx_of_lt (by rw [List.length_ofFn]; exact i.isLt),
          List.length_ofFn, Nat.add_sub_cancel]
      · rw [List.getElem_ofFn, List.getElem_eraseIdx, Function.comp_apply, Fin.succAbove]
        simp only [Fin.lt_def, List.getElem_ofFn, apply_ite x]
        rfl
    rw [← h2, ← h1, ← matchingSum_eq, matchingSum_first hs x o ℏ b hV' hF
      (V := fun i => V (x i)) fun i => hi _ (List.get_mem (y :: K) i), h2, ← removalSum_eq]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
    rw [matchingSum_eq, h3]
    rfl

end Leaf

end HTProof.Pairing
end
