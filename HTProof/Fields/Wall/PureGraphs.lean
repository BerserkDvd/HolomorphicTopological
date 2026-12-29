module

public import HTProof.Fields.Wall.Copies
public import HTProof.Fields.Wall.StepField

/-!
# Graphs with a vertex which has only letters `e`

Layer F, for statement D13 of `SPEC.md`. In the theory with the additional letters `e` and `f` let
the letter `f` occur only in sources, which are words with this single letter. Consider a connected
graph with a vertex which has only letters `e`. Such a letter can only be joined to the letter `f`
of a source, and a source has no other letter. So all other vertices of the graph are sources
(`star_labels`), and the integral of the graph contains only the test function of `e`. It is the
same for all test fields of the given theory (`wordTuple_same`, `markedTuple_same`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator TensorProduct JetWord Graph
open scoped Classical

/-! ### The graphs with a vertex which has only letters `e` -/

/-- **A connected graph with a vertex which has only letters `e`** has only letters `e` and `f`, if
a letter `e` is joined only to letters `f`, and a letter `f` is alone at its vertex. Here `w l` is
the vertex and `a l` the label of the letter `l`. -/
theorem star_labels {L : Type} {k n : ℕ} {w : Fin k → Fin (n+1)} {a : Fin k → L} {e f : L}
    {v₀ : Fin (n+1)} (h0 : ∀ l, w l = v₀ → a l = e) (h1 : ∀ l m, a l = f → w l = w m → l = m)
    (p : Matching w) (hp : (graph p).Connected)
    (h2 : ∀ d ∈ p.val, (a (ofLex d).1 = e → a (ofLex d).2 = f) ∧
      (a (ofLex d).2 = e → a (ofLex d).1 = f)) (l : Fin k) : a l = e ∨ a l = f := by
  let Joined (l m : Fin k) : Prop := toLex (l, m) ∈ p.val ∨ toLex (m, l) ∈ p.val
  -- a letter is joined to at most one other letter
  have h3 {l m m' : Fin k} (h : Joined l m) (h' : Joined l m') : m = m' := by
    have h4 {d d' : Edge k} (hd : d ∈ p.val) (hd' : d' ∈ p.val) (hl : l ∈ ends d)
        (hl' : l ∈ ends d') : d = d' := by_contra fun hn =>
      Finset.disjoint_left.mp (p.prop.unique d hd d' hd' hn) hl hl'
    rcases h with h | h <;> rcases h' with h' | h' <;>
      have h5 := h4 h h' (by simp [ends]) (by simp [ends]) <;>
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h5
    exacts [h5.2, h5.2.trans h5.1, h5.1.trans h5.2, h5.1]
  -- every vertex is `v₀` or a source which is joined to it
  have h4 (v : Fin (n+1)) : v = v₀ ∨ ∃ l m, w l = v ∧ a l = f ∧ w m = v₀ ∧ Joined l m := by
    induction hp v₀ v with
    | refl => exact .inl rfl
    | @tail v v' _ hv ih =>
      obtain ⟨l, m, hl, hm, hj, he⟩ : ∃ l m, w l = v ∧ w m = v' ∧ Joined l m ∧
          (a l = e → a m = f) := by
        obtain ⟨b, hb | hb⟩ := hv
        · exact ⟨_, _, hb.1, hb.2, .inl (label_mem p b), (h2 _ (label_mem p b)).1⟩
        · exact ⟨_, _, hb.2, hb.1, .inr (label_mem p b), (h2 _ (label_mem p b)).2⟩
      rcases ih with h5 | ⟨l', m', h5, h6, h7, h8⟩
      · exact .inr ⟨m, l, hm, he (h0 l (hl.trans h5)), hl.trans h5, hj.symm⟩
      · obtain rfl := h1 l' l h6 (h5.trans hl.symm)
        exact .inl (hm.symm.trans ((congrArg w (h3 hj h8)).trans h7))
  rcases h4 (w l) with h5 | ⟨l', _, h5, h6, _⟩
  · exact .inl (h0 l h5)
  · exact .inr (h1 l' l h6 h5 ▸ h6)

/-! ### Test fields with the same components for `e` and `f` -/

section Same

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {H T n : ℕ}

/-- The two test fields have the same components for the letter `m`. -/
def TestField.SameOn {odd : ι → Bool} (φ φ' : TestField odd H T σ J) (m : ι) : Prop :=
  φ.fn m = φ'.fn m ∧ φ.forms m = φ'.forms m ∧ φ.params m = φ'.params m

section

variable {odd : ι → Bool} {φ φ' : TestField odd H T σ J} {k : ℕ} {a : Fin k → ι}
  (h : ∀ j, φ.SameOn φ' (a j))

include h

omit [Fintype σ] [Fintype J] in
theorem TestField.remainderForm_same {n : ℕ} (j : Fin k → J) (ρ : Fin k → Fin n)
    (l : List (Fin k × Fin H)) : φ.remainderForm a j ρ l = φ'.remainderForm a j ρ l := by
  simp only [remainderForm, differentials, fun i => (h i).1, fun i => (h i).2.1]

omit [Fintype J] in
theorem TestField.coefficient_same (j : Fin k → J) :
    φ.coefficient a j = φ'.coefficient a j := by
  simp only [coefficient, fun i => (h i).2.1, fun i => (h i).2.2]

theorem TestField.edgePolynomial_same {m : ℕ} (w : Fin k → Fin (n+1)) (B : Graph (n+1) m) (r : R)
    (hk : 0 < k) (hg : B.Connected) (P : EdgeJets m (Fin k) H) :
    φ.edgePolynomial a w B r hk hg P = φ'.edgePolynomial a w B r hk hg P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [edgePolynomial_monomial, edgePolynomial_monomial]
  cases m with
  | zero => rfl
  | succ m => simp only [edgeWord, remainderForm_same h, coefficient_same h]

omit h in
theorem Defect.Intrinsic.polynomial_same {h t r s m : ℕ} {φ φ' : TestField odd (h+r) (t+s) σ J}
    (hφ : ∀ j, φ.SameOn φ' (a j)) (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (w : Fin k → Fin (n+1)) (b : R) (B : Graph (n+1) m) (hg : B.Connected) (hk : 0 < k)
    (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D) (P : EdgeJets m (Fin k) (h+r)) :
    polynomial φ D hd hu a w b B hg hk E he P = polynomial φ' D hd hu a w b B hg hk E he P := by
  refine Finset.sum_congr rfl fun q _ => congrArg _ ?_
  cases m with
  | zero => rfl
  | succ m => simp only [edgeWord, TestField.remainderForm_same hφ, TestField.coefficient_same hφ]

end

/-- In the words `x` at the vertices the letter `f` is the only letter of its word. The word `x v₀`
has only letters `e`. -/
theorem star_words {L : Type} {e f : L} {x : Fin (n+1) → JetWord L H}
    (hx : ∀ v, (∀ j, (x v).label j ≠ f) ∨ (x v).len = 1) {v₀ : Fin (n+1)}
    (h0 : ∀ j, (x v₀).label j = e) (p : Matching (JetWord.owner x)) (hp : (graph p).Connected)
    (h2 : ∀ d ∈ p.val, (JetWord.labels x (ofLex d).1 = e → JetWord.labels x (ofLex d).2 = f) ∧
      (JetWord.labels x (ofLex d).2 = e → JetWord.labels x (ofLex d).1 = f)) (l) :
    JetWord.labels x l = e ∨ JetWord.labels x l = f := by
  refine star_labels (v₀ := v₀) (fun l hl => ?_) (fun l m hl hm => ?_) p hp h2 l
  · obtain ⟨j, rfl⟩ := place_surj x hl
    exact (labels_place x v₀ j).trans (h0 j)
  · obtain ⟨v, hv⟩ : ∃ v, JetWord.owner x l = v := ⟨_, rfl⟩
    obtain ⟨j, rfl⟩ := place_surj x hv
    obtain ⟨j', rfl⟩ := place_surj x (hm.symm.trans hv)
    rw [labels_place] at hl
    have : Subsingleton (Fin (x v).len) := (hx v).resolve_left (fun h => h j hl) ▸ inferInstance
    rw [Subsingleton.elim j j']

/-- **The term of a tuple of words with a word which has only letters `e`** is the same for two test
fields with the same components for `e` and `f`. -/
theorem wordTuple_same (F : PairingData ι H T) {φ φ' : TestField F.odd H T σ J} {e f : ι}
    (hF : ∀ a b, F.pair a b ≠ 0 → (a = e → b = f) ∧ (b = e → a = f)) (he : φ.SameOn φ' e)
    (hf : φ.SameOn φ' f) (ℏ : R) (w : ℕ → ℂ) {x : Fin (n+1) → JetWord ι H}
    (hx : ∀ v, (∀ j, (x v).label j ≠ f) ∨ (x v).len = 1) {v₀ : Fin (n+1)}
    (h0 : ∀ j, (x v₀).label j = e) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) :
    wordTuple F φ ℏ w x u c = wordTuple F φ' ℏ w x u c := by
  cases n with
  | zero =>
    obtain rfl : v₀ = 0 := Subsingleton.elim (α := Fin 1) v₀ 0
    have h1 (j) : φ.SameOn φ' ((x 0).label j) := (congrArg _ (h0 j)).mpr he
    simp only [wordTuple, TestField.vertexTerm, TestField.vertexWord,
      TestField.remainderForm_same h1, TestField.coefficient_same h1]
  | succ n =>
    refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
    unfold PairingData.connectedTerm
    split
    swap
    · rfl
    rename_i hp
    by_cases hw : ∀ d ∈ p.val, F.fields.coeff (JetWord.labels x) d ≠ 0
    · have h1 (j) : φ.SameOn φ' ((JetWord.labels x ∘ freeLabel p) j) := by
        rcases star_words hx h0 p hp.1 (fun d hd => hF _ _ fun h => hw d hd (by
          unfold Fields.coeff
          split
          exacts [rfl, h])) (freeLabel p j) with h | h
        exacts [(congrArg _ h).mpr he, (congrArg _ h).mpr hf]
      rw [TestField.edgePolynomial_same h1]
    · push Not at hw
      obtain ⟨d, hd, hz⟩ := hw
      rw [wickFactor, Finset.prod_eq_zero hd hz, mul_zero, zero_smul, zero_smul]

/-- The same for vertices of both kinds. -/
theorem Defect.Intrinsic.markedTuple_same {h t : ℕ} (D : Finset (Fin (n+1)))
    (G : PairingData ι (h+0) (t+1)) (A : PairingData κ h t)
    {φ φ' : TestField (Sum.elim G.withStep.odd A.odd) (h+0) (t+1) σ J}
    (hφ : ∀ x : Bool, φ.SameOn φ' (.inl (.inr x))) (χ : Orientation) (ℏ : R)
    {x : Fin (n+1) → JetWord ((ι ⊕ Bool) ⊕ κ) (h+0)}
    (hx : ∀ v, (∀ j, (x v).label j ≠ .inl (.inr true)) ∨ (x v).len = 1) {v₀ : Fin (n+1)}
    (h0 : ∀ j, (x v₀).label j = .inl (.inr false)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) :
    markedTuple D G.withStep A φ χ ℏ x u c = markedTuple D G.withStep A φ' χ ℏ x u c := by
  unfold markedTuple
  split
  swap
  · rfl
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold term
  split
  swap
  · rfl
  rename_i hp
  dsimp only
  by_cases hw : ∀ d ∈ p.val, pair G.withStep A D (JetWord.owner x) (JetWord.labels x) d ≠ 0
  · have h1 (d) (hd : d ∈ p.val) : (JetWord.labels x (ofLex d).1 = .inl (.inr false) →
        JetWord.labels x (ofLex d).2 = .inl (.inr true)) ∧ (JetWord.labels x (ofLex d).2 =
          .inl (.inr false) → JetWord.labels x (ofLex d).1 = .inl (.inr true)) := by
      have h2 := hw d hd
      unfold pair at h2
      split at h2
      · exact (h2 rfl).elim
      generalize JetWord.labels x (ofLex d).1 = a at h2 ⊢
      generalize JetWord.labels x (ofLex d).2 = b at h2 ⊢
      rcases a with (i | _ | _) | i <;> rcases b with (j | _ | _) | j <;>
        simp_all [PairingData.withStep]
    have h2 (j) : φ.SameOn φ' ((JetWord.labels x ∘ freeLabel p) j) := by
      rcases star_words hx h0 p hp.1 h1 (freeLabel p j) with h | h
      exacts [(congrArg _ h).mpr (hφ false), (congrArg _ h).mpr (hφ true)]
    rw [polynomial_same h2]
  · push Not at hw
    obtain ⟨d, hd, hz⟩ := hw
    rw [wickFactor, Finset.prod_eq_zero hd hz, mul_zero, mul_zero, zero_smul, zero_smul]

end Same

end HTProof.Pairing
end
