module

public import HTProof.Fields.SourceGraph
public import HTProof.Fields.SourceWords

/-!
# The background made by a source on a defect

Layer F, for statement D21 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^(t+s)`, of dimension `d`, and the
defect is `ℂ^h × ℝ^t`, of dimension `p = h+t`. In `SourcedBackground.lean` a background `e` of the
bulk is a field with a conjugate field `f`: the density of the bulk has the term `e O`, and the
coupling of the defect has the source `k f`. In this file we compute the effective action in the
simplest case. The result is the background which the source makes, with its sign.

**The theorem.** Let the coupling of the bulk be `∑_i e w_i ⊗ x_i` (`backgroundFamily`), where the
`w_i` are products of fields with holomorphic derivatives, of the parity of `p+1`, and no two of
their letters are paired. Let the coupling of the defect be the source `f ⊗ k` (`singleSource`). The
coefficients are even, and `k` commutes with the `x_i`. Let the components `e` and `f` of the test
field `φ` be zero. Then for `0 < ε` the regulated effective action between the scales `ε` and `L` is

  `∑_i ∫ σ P_[ε,L](x_N) w_i(φ)(x) ⊗ x_i k`,   `σ = (-1)^(p (r+s-1) + r t)`   (`regulated_source`).

Here `x_N` are the coordinates of `x` normal to the defect, and `P_[ε,L]` is the propagator of the
normal directions between the two scales (`normalBackground`, `sourceSign`). The action contains all
graphs with fewer than `N` vertices, for any `N ≥ 3`. For `ε → 0` one gets the effective action at
the scale `L` (`tendsto_source`).

So the source `k f` gives the background `e` the value `σ k P_[ε,L]`. In precise terms, the sum
above is the value of the terms `e w_i ⊗ x_i` at the test field with the component `e = σ P_[ε,L]`,
times `k` (`regulated_source_field`). Test fields have compact support, so this component is
prescribed only on the supports of the other fields.

**All scales.** For `ε → 0` and `L → ∞` the form `P_[ε,L]` tends to the form `normalForm` of
`Universal/NormalPropagator.lean` (`tendsto_normalBackground`).

* For an interface, `(r,s) = (0,1)`, the sign is `σ = 1`, and the background is `-(k/2) sign u`
  (`sourceSign_wall`, `tendsto_normalBackground_wall`).
* For one complex normal direction it is `σ = (-1)^t`, and the background is `-(-1)^t k/z`
  (`sourceSign_pole`, `normalForm_pole`).
* For one complex and one real normal direction it is `σ = (-1)^h` (`sourceSign_monopole`,
  `normalForm_monopole`).

**The proof.** Only `e` and `f` are paired, and every word contains one of them. So every vertex has
at most one edge, and a connected graph has at most two vertices (`mixed_zero`). The graphs with
one vertex vanish, because the components `e` and `f` of the test field are zero (`bulk_graphs`,
`defect_graphs`). There remain the graphs with one vertex in the bulk, one vertex on the defect, and
one edge. The test form does not depend on the position on the defect, and the integral over this
position gives the propagator of the normal directions (`integral_edge` in
`Universal/SourceEdge.lean`). With the Wick factor it has the sign `σ` for both orders of the two
vertices (`wick_first`, `wick_second` in `SourceWords.lean`). So the two orders cancel the factor
`1/2!`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Source

open MvPolynomial Graph Operator JetWord TensorProduct Koszul
open Graph.Defect.Intrinsic (Diagram Series)
open scoped Classical

variable {ι κ M σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ}
  [Ring R] [Algebra ℂ R]

/-! ### The graph with two vertices -/

section TwoVertices

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {m : M} {w : JetWord ι (h+r)}
  (φ : TestField (sourced M G).odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) (ℏ c : R)
  {ε : ℝ} (hε : 0 < ε) (L : ℝ) {D : Finset (Fin 2)} (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (hw : (-1 : ℂ) ^ degree G.odd w = (-1) ^ (h+t+1)) (hc : 0 < r+s)
  (hp : ∀ i j, G.pair (w.label i) (w.label j) = 0)

/-- The integral of `P_[ε,L](x_N) w(φ)(x)` over the bulk: the propagator of the normal directions in
front of the fields of the word `w`. -/
abbrev backgroundValue (ε L : ℝ) (w : JetWord ι (h+r)) : Grassmann σ :=
  φ.integrateWith (normalBackground h t ε L) (Sum.inl ∘ w.label) (tensorJets w.jet)

include hε hw hc hp in
/-- **The two words `e_m w` and `f_m`**, if the bulk vertex is the first one. -/
theorem sum_first (h0 : 0 ∉ D) (h1 : 1 ∈ D) : ∑ p : Matching (side (w.len+1) 1),
      matchValue (sourced M G) A (ambientTest (sourced M G) A φ ψ) ℏ c ε L hd hu
        (Fin.append (backgroundLabels κ m w) (sourceLabels ι κ h m))
          (Fin.append (Fin.cons 1 w.jet) fun _ => 1) p =
    (sourceSign h t r s • backgroundValue φ ε L w) ⊗ₜ c := by
  let y := Fin.append (backgroundLabels κ m w) (sourceLabels ι κ h m)
  let g : Fin w.len → Fin (w.len+1+1) := fun a => Fin.castAdd 1 a.succ
  rw [Fintype.sum_eq_single (onePair (side_mono (w.len+1) 1) (side_left 0) (side_right 0))
    fun p hn => matchValue_zero (side_mono (w.len+1) 1) (side_left 0) (side_right 0) ?_ p hn]
  · refine (matchValue_onePair (side_mono (w.len+1) 1) (side_left 0) (side_right 0) h0 h1 hc hε
      (Fin.append_left _ _ _) (Fin.append_right _ _ _) (g := g) ?_ ?_ w.pos fun a =>
        side_left _).trans ?_
    · exact (Fin.strictMono_castAdd 1).comp Fin.strictMono_succ
    · intro a
      induction a using Fin.addCases with
      | left a =>
        induction a using Fin.cases with
        | zero =>
          exact iff_of_false (fun h => h.1 rfl) fun ⟨c, hc⟩ =>
            Fin.succ_ne_zero c (Fin.castAdd_injective _ _ hc)
        | succ a =>
          exact iff_of_true ⟨fun h => Fin.succ_ne_zero a (Fin.castAdd_injective _ _ h),
            fun h => absurd (congrArg Fin.val h) (by simp; omega)⟩ ⟨a, rfl⟩
      | right a =>
        exact iff_of_false (fun h => h.2 (congrArg _ (Subsingleton.elim a 0))) fun ⟨c, hc⟩ =>
          absurd (congrArg Fin.val hc) (by simp [g]; omega)
    · rw [pair_allFields (sourced M G) A h0, wick_first G A m hw hc]
      have h2 : y ∘ g = Sum.inl ∘ Sum.inl ∘ w.label := funext fun a => Fin.append_left _ _ _
      have h3 : (Fin.append (Fin.cons 1 w.jet : Fin (w.len+1) → _) fun _ : Fin 1 => 1) ∘ g =
        w.jet := funext fun a => Fin.append_left _ _ _
      rw [show y ∘ g = _ from h2, h3]
      rfl
  · intro a b hab hn
    refine (paired_letters (m := m) (S := Set.range w.label) (P := (· = Fin.castAdd 1 0))
      (Q := (· = Fin.natAdd (w.len+1) 0)) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hp i j)
        (fun a => ?_) hn).resolve_right ?_
    · induction a using Fin.addCases with
      | left a =>
        induction a using Fin.cases with
        | zero => exact .inl ⟨rfl, Fin.append_left _ _ _⟩
        | succ a => exact .inr (.inr ⟨_, ⟨a, rfl⟩, Fin.append_left _ _ _⟩)
      | right a => exact .inr (.inl ⟨congrArg _ (Subsingleton.elim a 0), Fin.append_right _ _ _⟩)
    · rintro ⟨rfl, rfl⟩
      exact absurd hab (by simp [Fin.lt_def])

include hε hc hp in
/-- **The two words `f_m` and `e_m w`**, if the bulk vertex is the second one. -/
theorem sum_second (h0 : 0 ∈ D) (h1 : 1 ∉ D) : ∑ p : Matching (side 1 (w.len+1)),
      matchValue (sourced M G) A (ambientTest (sourced M G) A φ ψ) ℏ c ε L hd hu
        (Fin.append (sourceLabels ι κ h m) (backgroundLabels κ m w))
          (Fin.append (fun _ => 1) (Fin.cons 1 w.jet)) p =
    (sourceSign h t r s • backgroundValue φ ε L w) ⊗ₜ c := by
  let y := Fin.append (sourceLabels ι κ h m) (backgroundLabels κ m w)
  let g : Fin w.len → Fin (1+(w.len+1)) := fun a => Fin.natAdd 1 a.succ
  rw [Fintype.sum_eq_single (onePair (side_mono 1 (w.len+1)) (side_left 0) (side_right 0))
    fun p hn => matchValue_zero (side_mono 1 (w.len+1)) (side_left 0) (side_right 0) ?_ p hn]
  · refine (matchValue_onePair (side_mono 1 (w.len+1)) (side_left 0) (side_right 0) h1 h0 hc hε
      (Fin.append_left _ _ _) (Fin.append_right _ _ _) (g := g) ?_ ?_ w.pos fun a =>
        side_right _).trans ?_
    · exact (Fin.strictMono_natAdd 1).comp Fin.strictMono_succ
    · intro a
      induction a using Fin.addCases with
      | left a =>
        exact iff_of_false (fun h => h.1 (congrArg _ (Subsingleton.elim a 0))) fun ⟨c, hc⟩ =>
          absurd (congrArg Fin.val hc) (by simp [g])
      | right a =>
        induction a using Fin.cases with
        | zero =>
          exact iff_of_false (fun h => h.2 rfl) fun ⟨c, hc⟩ =>
            Fin.succ_ne_zero c (Fin.natAdd_injective _ _ hc)
        | succ a =>
          exact iff_of_true ⟨fun h => absurd (congrArg Fin.val h) (by simp),
            fun h => Fin.succ_ne_zero a (Fin.natAdd_injective _ _ h)⟩ ⟨a, rfl⟩
    · rw [pair_allFields (sourced M G) A h1, wick_second G A m hc]
      have h2 : y ∘ g = Sum.inl ∘ Sum.inl ∘ w.label := funext fun a => Fin.append_right _ _ _
      have h3 : (Fin.append (fun _ : Fin 1 => 1) (Fin.cons 1 w.jet : Fin (w.len+1) → _)) ∘ g =
        w.jet := funext fun a => Fin.append_right _ _ _
      rw [show y ∘ g = _ from h2, h3]
      rfl
  · intro a b hab hn
    refine (paired_letters (m := m) (S := Set.range w.label) (P := (· = Fin.natAdd 1 0))
      (Q := (· = Fin.castAdd (w.len+1) 0)) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hp i j)
        (fun a => ?_) hn).resolve_left ?_
    · induction a using Fin.addCases with
      | left a => exact .inr (.inl ⟨congrArg _ (Subsingleton.elim a 0), Fin.append_left _ _ _⟩)
      | right a =>
        induction a using Fin.cases with
        | zero => exact .inl ⟨rfl, Fin.append_right _ _ _⟩
        | succ a => exact .inr (.inr ⟨_, ⟨a, rfl⟩, Fin.append_right _ _ _⟩)
    · rintro ⟨rfl, rfl⟩
      exact absurd hab (by simp [Fin.lt_def])

end TwoVertices

/-! ### The other graphs -/

section OtherGraphs

open IntegralSum (value)

variable {H T : ℕ} {ε L : ℝ}

/-- The graph with one vertex gives zero if a field of the word is zero. -/
theorem value_vertexTerm {odd : ι → Bool} (φ : TestField odd H T σ J) (c : R) (x : JetWord ι H)
    {i : Fin x.len} (hi : ∀ j, φ.fn (x.label i) j = 0) :
    value (Wick.feynman ε L) (φ.vertexTerm c x) = 0 := by
  have h1 (j : Fin x.len → J) (l) : φ.remainderForm x.label j (fun _ => (0 : Fin 1)) l = 0 :=
    funext fun y => partialJet_separated_zero _ _ _ _ _ i (by rw [hi, tsupport_zero]; exact id)
  simp only [TestField.vertexTerm, TestField.vertexWord, map_sum, map_smul,
    IntegralSum.value_single, Wick.feynman, h1, Pi.zero_apply, map_zero,
    MeasureTheory.integral_zero, zero_smul, Finset.sum_const_zero, smul_zero]

/-- A connected graph with at least two vertices gives zero if no two letters of its words are
paired. -/
theorem connectedTerm_zero (G : PairingData ι H T) (φ : TestField G.odd H T σ J) {n : ℕ}
    {x : Fin (n+1) → JetWord ι H} (hx : ∀ v u a c, G.pair ((x v).label a) ((x u).label c) = 0)
    (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (ℏ : R) (hn : 0 < n)
    (p : Matching (JetWord.owner x)) : G.connectedTerm φ ℏ x u c p = 0 := by
  unfold PairingData.connectedTerm
  split
  · rename_i hp
    have : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨z, hz⟩ := exists_ne (0 : Fin (n+1))
    obtain ⟨e, he, -⟩ := exists_paired p hp.1 hz
    have h1 : G.fields.coeff (JetWord.labels x) e = 0 := ite_eq_iff.mpr (or_iff_not_imp_left.mpr
      fun h => ⟨fun h2 => h ⟨h2, rfl⟩, hx _ _ _ _⟩)
    rw [wickFactor, Finset.prod_eq_zero he h1, mul_zero, zero_smul]
  · rfl

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {m : M} {b : Family ι (h+r) R}
  (φ : TestField (sourced M G).odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) (ℏ k : R) (N : ℕ)
  (hp : ∀ i j a c, G.pair ((b.word i).label a) ((b.word j).label c) = 0)

include hp in
/-- The graphs with bulk vertices only give zero, if the test field has no component `e_m`. -/
theorem bulk_graphs (he : ∀ j, φ.fn (.inr (.inr (m, ∅))) j = 0) :
    value (Wick.feynman ε L) ((sourced M G).expansion φ ℏ (backgroundFamily m b).word
      (backgroundFamily m b).parity (backgroundFamily m b).coeff N) = 0 := by
  have h1 (i j : b.Index) (a : Fin ((b.word i).len+1)) (c : Fin ((b.word j).len+1)) :
      (sourced M G).pair ((backgroundWord m (b.word i)).label a)
        ((backgroundWord m (b.word j)).label c) = 0 := by
    induction a using Fin.cases with
    | zero => induction c using Fin.cases <;> rfl
    | succ a =>
      induction c using Fin.cases with
      | zero => rfl
      | succ c => exact hp i j a c
  have h2 (i : (backgroundFamily m b).Index) : value (Wick.feynman ε L)
      (φ.vertexTerm ((backgroundFamily m b).coeff i) ((backgroundFamily m b).word i)) = 0 :=
    value_vertexTerm φ _ _ (i := (0 : Fin ((b.word i).len+1))) he
  simp only [PairingData.expansion, PairingData.connectedExpansion, PairingData.connectedOrder,
    map_add, map_sum, map_smul]
  rw [Finset.sum_eq_zero fun i _ => h2 i, zero_add]
  refine Finset.sum_eq_zero fun n _ => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ =>
    Finset.sum_eq_zero fun p _ => ?_)
  rw [connectedTerm_zero (sourced M G) φ (fun v u a c => h1 _ _ a c) _ _ ℏ n.succ_pos, map_zero]

/-- The graphs with vertices on the defect only give zero, if the test field has no component
`f_m`. -/
theorem defect_graphs (hf : ∀ j, φ.fn (.inr (.inl (m, ∅))) j = 0) :
    value (Wick.feynman ε L) ((theory (sourced M G).odd A r).expansion
      (test (sourced M G).odd A φ ψ) ℏ (singleSource ι κ h r m k).word
        (singleSource ι κ h r m k).parity (singleSource ι κ h r m k).coeff N) = 0 := by
  have h1 (j : J) : (test (sourced M G).odd A φ ψ).fn (.inl (.inr (.inl (m, ∅)), 0)) j = 0 := by
    change (if _ then Normal.trace 0 (φ.fn (.inr (.inl (m, ∅))) j ∘ _) else 0) = 0
    rw [hf]
    exact (congrArg (ite _ · 0) (Normal.trace_zero _)).trans (ite_self _)
  simp only [PairingData.expansion, PairingData.connectedExpansion, PairingData.connectedOrder,
    map_add, map_sum, map_smul]
  rw [Finset.sum_eq_zero fun i _ => value_vertexTerm _ _ _ (i := (0 : Fin 1)) h1, zero_add]
  refine Finset.sum_eq_zero fun n _ => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ =>
    Finset.sum_eq_zero fun p _ => ?_)
  rw [connectedTerm_zero _ _ (fun v u a c => rfl) _ _ ℏ n.succ_pos, map_zero]

variable (κ m b) in
/-- All words, as words in the letters of the bulk and of the defect. -/
abbrev wordAt : (backgroundFamily m b).Index ⊕ (singleSource ι κ h r m k).Index →
    JetWord ((ι ⊕ ((M × Finset (Fin h)) ⊕ (M × Finset (Fin h)))) ⊕ κ) (h+r) :=
  Sum.elim (bulkWord κ ∘ (backgroundFamily m b).word) (defectWord ∘ (singleSource ι κ h r m k).word)

omit [Ring R] [Algebra ℂ R] in
/-- The letters of the words. -/
theorem letter_cases (q : (backgroundFamily m b).Index ⊕ (singleSource ι κ h r m k).Index)
    (a : Fin (wordAt κ m b k q).len) :
    ((q.isRight = false ∧ a.val = 0) ∧
        (wordAt κ m b k q).label a = .inl (.inr (.inr (m, ∅)))) ∨
      ((q.isRight = true ∧ a.val = 0) ∧
        (wordAt κ m b k q).label a = .inl (.inr (.inl (m, ∅)))) ∨
      ∃ i ∈ Set.range fun c : (i : b.Index) × Fin (b.word i).len => (b.word c.1).label c.2,
        (wordAt κ m b k q).label a = .inl (.inl i) := by
  rcases q with i | u
  · change Fin ((b.word i).len+1) at a
    induction a using Fin.cases with
    | zero => exact .inl ⟨⟨rfl, rfl⟩, rfl⟩
    | succ a => exact .inr (.inr ⟨_, ⟨⟨i, a⟩, rfl⟩, rfl⟩)
  · change Fin 1 at a
    exact .inr (.inl ⟨⟨rfl, Nat.lt_one_iff.mp a.isLt⟩, rfl⟩)

include hp in
/-- **A graph with vertices of both kinds** has only two vertices. -/
theorem mixed_zero {n : ℕ} (hn : 1 < n)
    (e : Fin (n+1) → (backgroundFamily m b).Index ⊕ (singleSource ι κ h r m k).Index) :
    Finite.mixedTuple φ ψ ℏ (backgroundFamily m b) (singleSource ι κ h r m k) (fun _ _ _ => 1) e =
      0 := by
  unfold Finite.mixedTuple
  split
  swap
  · rfl
  refine Finset.sum_eq_zero fun p _ => ?_
  unfold term
  split
  swap
  · rfl
  rename_i hq
  let X := wordAt κ m b k ∘ e
  suffices h1 : ∏ f ∈ p.val, pair (sourced M G) A (marked e) (JetWord.owner X)
      (JetWord.labels X) f = 0 by
    refine smul_eq_zero_of_left ?_ _
    rw [wickFactor]
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h1)
  by_contra h1
  -- the first letter of a word of the bulk and of the defect
  let first (o : Bool) (i : Fin (JetWord.size X)) : Prop :=
    (e (JetWord.owner X i)).isRight = o ∧ (ofLex (JetWord.index X i)).2.val = 0
  have h2 (o : Bool) (i j) (hij : JetWord.owner X i = JetWord.owner X j) (hi : first o i)
      (hj : first o j) : i = j := by
    obtain ⟨v, a, a', rfl, rfl⟩ := JetWord.same_owner X hij
    have h3 (a : Fin (X v).len) : (ofLex (JetWord.index X (JetWord.place X v a))).2.val = a.val :=
      congrArg (fun q : JetWord.Places X => (ofLex q).2.val) ((JetWord.index X).apply_symm_apply _)
    exact congrArg _ (Fin.ext ((h3 a).symm.trans (hi.2.trans (hj.2.symm.trans (h3 a')))))
  have h3 (f) (hf : f ∈ p.val) := paired_letters (A := A) (D := marked e) (z := JetWord.owner X)
    (y := JetWord.labels X) (P := first false) (Q := first true) (S := Set.range
      fun c : (i : b.Index) × Fin (b.word i).len => (b.word c.1).label c.2)
      (by rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩; exact hp _ _ _ _) (fun i => letter_cases k _ _)
        (a := (ofLex f).1) (b := (ofLex f).2) (Finset.prod_ne_zero_iff.mp h1 f hf)
  have hl (i) (hi : first false i) : JetWord.owner X i ∈ (marked e)ᶜ := Finset.mem_compl.mpr
    fun h => Bool.false_ne_true (hi.1.symm.trans (Finset.mem_filter.mp h).2)
  have hr (i) (hi : first true i) : JetWord.owner X i ∈ marked e :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩
  have h4 : p.val.card ≤ (marked e)ᶜ.card := card_pairs_le p (first false) _ (fun f hf =>
    (h3 f hf).elim (fun h => ⟨_, by simp [ends], h.1, hl _ h.1⟩)
      fun h => ⟨_, by simp [ends], h.2, hl _ h.2⟩) (h2 false)
  have h5 : p.val.card ≤ (marked e).card := card_pairs_le p (first true) _ (fun f hf =>
    (h3 f hf).elim (fun h => ⟨_, by simp [ends], h.2, hr _ h.2⟩)
      fun h => ⟨_, by simp [ends], h.1, hr _ h.1⟩) (h2 true)
  have h6 := edge_bound (graph p) hq.1
  have h7 := Finset.card_add_card_compl (marked e)
  rw [Fintype.card_fin] at h7
  omega

end OtherGraphs

/-! ### The effective action -/

section Main

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {m : M} {b : Family ι (h+r) R}
  (φ : TestField (sourced M G).odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) (ℏ k : R)
  {ε : ℝ} (hε : 0 < ε) (L : ℝ) {N : ℕ} (hN : 3 ≤ N) (hc : 0 < r+s)
  (hp : ∀ i j a c, G.pair ((b.word i).label a) ((b.word j).label c) = 0)
  (hw : ∀ i, (-1 : ℂ) ^ degree G.odd (b.word i) = (-1) ^ (h+t+1))
  (hb : ∀ i, b.parity i = 0) (hk : ∀ i, Commute k (b.coeff i))

include hε hc hp hw hb in
/-- The words `e_m w` and `f_m`, if the bulk vertex is the first one. -/
theorem eval_first (i : b.Index) : Series.eval (Diagram.feynman ε L)
    (Finite.mixedTuple φ ψ ℏ (backgroundFamily m b) (singleSource ι κ h r m k) (fun _ _ _ => 1)
      ![.inl i, .inr ()]) =
        (sourceSign h t r s • backgroundValue φ ε L (b.word i)) ⊗ₜ (b.coeff i * k) := by
  have h0 : 0 ∉ marked ![Sum.inl (β := Unit) i, .inr ()] := by simp [marked]
  have h1 : 1 ∈ marked ![Sum.inl (β := Unit) i, .inr ()] := by simp [marked]
  unfold Finite.mixedTuple
  rw [dite_eq_left ⟨⟨1, h1⟩, ⟨0, Finset.mem_compl.mpr h0⟩⟩, map_sum]
  refine (sum_words (x := bulkWord κ (backgroundWord m (b.word i)))
    (y := defectWord ((singleSource ι κ h r m k).word ())) _ _ _ ℏ ε L _ _
      (funext fun v => by fin_cases v <;> rfl)
        (funext fun v => by fin_cases v; exacts [hb i, rfl]) _).trans ?_
  rw [singleSource_jet]
  exact sum_first φ ψ ℏ _ hε L _ _ (hw i) hc (hp i i) h0 h1

include hε hc hp hb hk in
/-- The words `f_m` and `e_m w`, if the bulk vertex is the second one. -/
theorem eval_second (i : b.Index) : Series.eval (Diagram.feynman ε L)
    (Finite.mixedTuple φ ψ ℏ (backgroundFamily m b) (singleSource ι κ h r m k) (fun _ _ _ => 1)
      ![.inr (), .inl i]) =
        (sourceSign h t r s • backgroundValue φ ε L (b.word i)) ⊗ₜ (b.coeff i * k) := by
  have h0 : 0 ∈ marked ![.inr (), Sum.inl (β := Unit) i] := by simp [marked]
  have h1 : 1 ∉ marked ![.inr (), Sum.inl (β := Unit) i] := by simp [marked]
  unfold Finite.mixedTuple
  rw [dite_eq_left ⟨⟨0, h0⟩, ⟨1, Finset.mem_compl.mpr h1⟩⟩, map_sum]
  refine (sum_words (x := defectWord ((singleSource ι κ h r m k).word ()))
    (y := bulkWord κ (backgroundWord m (b.word i))) _ _ _ ℏ ε L _ _
      (funext fun v => by fin_cases v <;> rfl)
        (funext fun v => by fin_cases v; exacts [rfl, hb i]) _).trans ?_
  rw [singleSource_jet, ← (hk i).eq]
  exact sum_second φ ψ ℏ _ hε L _ _ hc (hp i i) h0 h1

include hε hN hc hp hw hb hk in
/-- **The source on the defect turns the background into the propagator of the normal directions.**
Let the coupling of the bulk be `∑_i e_m w_i ⊗ x_i` and that of the defect `f_m ⊗ k`. No two letters
of the words `w_i` are paired, these words have the parity of `h+t+1`, the `x_i` are even, and `k`
commutes with them. If the components `e_m` and `f_m` of the test field `φ` are zero, the regulated
effective action between the scales `ε` and `L` is the sum of the integrals of
`σ P_[ε,L](x_N) w_i(φ)(x)`, times `x_i k`, with the sign `σ` of `sourceSign`. -/
theorem regulated_source (he : ∀ j, φ.fn (.inr (.inr (m, ∅))) j = 0)
    (hf : ∀ j, φ.fn (.inr (.inl (m, ∅))) j = 0) :
    Finite.regulated φ ψ ℏ (backgroundFamily m b) (singleSource ι κ h r m k) N ε L =
      ∑ i, (sourceSign h t r s • backgroundValue φ ε L (b.word i)) ⊗ₜ (b.coeff i * k) := by
  let T (e : Fin 2 → (backgroundFamily m b).Index ⊕ (singleSource ι κ h r m k).Index) :
      Response σ R := Series.eval (Diagram.feynman ε L)
    (Finite.mixedTuple φ ψ ℏ (backgroundFamily m b) (singleSource ι κ h r m k) (fun _ _ _ => 1) e)
  have h1 (e) (h1 : ¬((marked e).Nonempty ∧ (marked e)ᶜ.Nonempty)) : T e = 0 := by
    simp only [T]
    unfold Finite.mixedTuple
    rw [dite_eq_right h1, map_zero]
  have h2 (i j : b.Index) : T ![.inl i, .inl j] = 0 := h1 _ fun ⟨⟨v, hv⟩, _⟩ => by
    fin_cases v <;> exact Bool.false_ne_true (Finset.mem_filter.mp hv).2
  have h3 (i j : Unit) : T ![.inr i, .inr j] = 0 := h1 _ fun ⟨_, ⟨v, hv⟩⟩ => by
    refine Finset.mem_compl.mp hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩)
    fin_cases v <;> rfl
  let V (i : b.Index) : Response σ R :=
    (sourceSign h t r s • backgroundValue φ ε L (b.word i)) ⊗ₜ (b.coeff i * k)
  -- the two orders of the vertices
  have h4 : ∑ e, T e = ∑ i, V i + ∑ i, V i := by
    refine ((finTwoArrowEquiv _).symm.sum_comp T).symm.trans ((Fintype.sum_prod_type _).trans
      ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_)))
    · refine (Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·) (Finset.sum_eq_zero fun j _ =>
        h2 i j) ?_).trans (zero_add _))
      exact (Fintype.sum_eq_single () fun u hu => absurd rfl hu).trans
        (eval_first φ ψ ℏ k hε L hc hp hw hb i)
    · refine (Fintype.sum_eq_single () fun u hu => absurd rfl hu).trans
        ((Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ =>
          eval_second φ ψ ℏ k hε L hc hp hb hk i) (Finset.sum_eq_zero fun j _ => h3 () j)).trans
            (add_zero _)))
  rw [Finite.regulated_sum φ ψ ℏ _ _ hε L N, Finite.feynmanSum, bulk_graphs φ ℏ N hp he,
    defect_graphs φ ψ ℏ k N hf, zero_add, zero_add, Finite.mixedSum, map_sum,
    Finset.sum_eq_single 0 (fun n _ hn => ?_) fun hn => ?_]
  · rw [Finite.mixedOrder, map_smul, map_sum]
    refine (congrArg _ h4).trans ?_
    rw [← two_smul ℂ, smul_smul]
    norm_num [Nat.factorial]
    rfl
  · rw [Finite.mixedOrder, Finset.sum_eq_zero fun e _ => mixed_zero φ ψ ℏ k hp (by omega) e,
      smul_zero, map_zero]
  · exact absurd (Finset.mem_range.mpr (by omega)) hn

open Filter Topology in
include hN hc hp hw hb hk in
/-- **The effective action at the scale `L`** is the limit of these integrals for `ε → 0`, for every
linear map `p` to a topological vector space. -/
theorem tendsto_source (he : ∀ j, φ.fn (.inr (.inr (m, ∅))) j = 0)
    (hf : ∀ j, φ.fn (.inr (.inl (m, ∅))) j = 0) (hd : 0 < h+t) {W : Type} [AddCommGroup W]
    [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    (p : Response σ R →ₗ[ℂ] W) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (∑ i, (sourceSign h t r s • backgroundValue φ ε L (b.word i)) ⊗ₜ
      (b.coeff i * k))) (𝓝[>] 0) (𝓝 (p (Finite.action φ ψ ℏ (backgroundFamily m b)
        (singleSource ι κ h r m k) N L))) := by
  refine (Finite.tendsto_regulated φ ψ ℏ _ _ p N hd hc hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [regulated_source φ ψ ℏ k hε L hN hc hp hw hb hk he hf]

include hε hN hc hp hw hb hk in
/-- **The source gives the background the value `σ k P_[ε,L]`.** Let the component `e_m` of the test
field `φ` have no parameters, and let it be the form `σ P_[ε,L](x_N)` at every position `x` in the
supports of all fields of one of the words `w_i`. Then the regulated effective action, with the
source `f_m ⊗ k` and for the test field without backgrounds and sources, is the value of the terms
`e_m w_i ⊗ x_i` at the test field `φ`, times `k`. -/
theorem regulated_source_field (he : ∀ j, φ.params (.inr (.inr (m, ∅))) j = ∅)
    (hE : ∀ i x, (∀ a, ∃ j, x 0 ∈ tsupport (φ.fn (.inl ((b.word i).label a)) j)) →
      φ.letterForm (.inr (.inr (m, ∅))) x = sourceSign h t r s • normalBackground h t ε L x) :
    Finite.regulated (φ.drop (·.isRight)) ψ ℏ (backgroundFamily m b) (singleSource ι κ h r m k)
      N ε L = ∑ i, φ.integrateWord (backgroundWord m (b.word i)) ⊗ₜ (b.coeff i * k) := by
  have h1 (c j) : (φ.drop (·.isRight)).fn (.inr c) j = 0 := φ.drop_fn (U := (·.isRight)) rfl j
  rw [regulated_source (φ.drop (·.isRight)) ψ ℏ k hε L hN hc hp hw hb hk (h1 _) (h1 _)]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ _) ?_
  refine Eq.trans ?_ (φ.integrateWord_cons he (Sum.inl ∘ (b.word i).label) (b.word i).jet).symm
  rw [φ.integrateWith_congr (a := Sum.inl ∘ (b.word i).label) (hE i), φ.integrateWith_smul]
  exact congrArg _ (φ.integrateWith_drop _ (fun _ => Bool.false_ne_true) _)

end Main

end HTProof.Pairing.Defect.Intrinsic.Source
end
