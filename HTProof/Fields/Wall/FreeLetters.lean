module

public import HTProof.Fields.MatchingFirstLetter
public import HTProof.Fields.PlaneWaveBulk
public import HTProof.Fields.TestSigns
public import HTProof.Fields.Wall.MatchingSums
public import HTProof.Fields.Wall.WordLists

/-!
# Letters which are evaluated on one function

Layer F, for statement D13 of `SPEC.md`. A theory is enlarged by a new even letter `e`, which is not
paired with the old letters and with itself (`Enlarges`). The test field `Φ` of the bigger theory is
the test field `φ` with one more component, a function `E` for the letter `e`
(`TestField.Extends`). In a list of letters the old letters are labelled by `some a`, and `none` is
the label of `e`.

**The letters `P(∂) e` are evaluated on `E`** (`listSum_free`): the sum over the matchings with a
free old letter is the sum over the matchings of the old letters, where the test form is multiplied
by the functions `P(∂) E` of the positions (`newWeight`). The matchings in which only letters `e`
are free do not depend on `φ`. So the sum over all matchings for `Φ` minus the one for a test field
which agrees with `Φ` on the letter `e` and vanishes on all other letters is the sum over the
matchings in which a letter different from `e` is free (`listSum_sub`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing
open TensorProduct Koszul Subword MvPolynomial
open TestField (directionsAt directionsAt_monomial)
open scoped Classical

variable {ν μ J σ R : Type} [LinearOrder σ] {odd : ν → Bool} {odd' : μ → Bool} {H T k l n : ℕ}

/-- **A test field with one more component.** The labels `i a` of `Φ` are the labels `a` of `φ`. The
additional component `none` is the function `E` for the letter `e`, without differentials and
parameters, and zero for the other letters. -/
structure TestField.Extends (Φ : TestField odd' H T σ (Option J)) (φ : TestField odd H T σ J)
    (i : ν → μ) (e : μ) (E : Space H T → ℂ) : Prop where
  fn_some : ∀ a j, Φ.fn (i a) (some j) = φ.fn a j
  fn_none : ∀ a, Φ.fn (i a) none = 0
  forms_some : ∀ a j, Φ.forms (i a) (some j) = φ.forms a j
  params_some : ∀ a j, Φ.params (i a) (some j) = φ.params a j
  fn_new : ∀ j, Φ.fn e j = j.elim E fun _ => 0
  forms_new : ∀ j, Φ.forms e j = ∅
  params_new : ∀ j, Φ.params e j = ∅

/-- The product of the functions `P(∂) E` for the letters `P(∂) e` of a list. -/
def newWeight (E : Space H T → ℂ) (K : List (Placed n (Option ν) H)) (z : Fin n → Space H T) : ℂ :=
  (K.map fun y => y.label.elim (applyJet y.jet E (z y.vertex)) fun _ => 1).prod

/-! ### The components of the test field -/

section Components

/-- Factors without differentials and parameters do not change the product of the parameters. -/
theorem Koszul.collect_embedding [Ring R] [Algebra ℂ R] (f : Fin k ↪o Fin l)
    {g t : Fin l → ℕ} {c : Fin l → R} (h : ∀ r, (∀ s, f s ≠ r) → g r = 0 ∧ t r = 0 ∧ c r = 1) :
    collect g t c Finset.univ = collect (g ∘ f) (t ∘ f) (c ∘ f) Finset.univ := by
  have h1 {k : ℕ} (c : Fin k → R) : (List.ofFn c).prod = orderedProduct c := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.ofFn_succ, List.prod_cons, ih, orderedProduct]
  have h2 {k : ℕ} (g t : Fin k → ℕ) (c : Fin k → R) : collect g t c Finset.univ =
      (∏ i, ∏ j, if i < j then interchange (t i) (g j) else 1) • orderedProduct c := by
    rw [collect, indices_univ, pairs_ofFn, List.map_ofFn, ← h1]
    rfl
  rw [h2, h2, Wave.orderedProduct_scalars f c (fun _ => 1)
    (fun r hr => by rw [(h r hr).2.2, map_one]) fun _ => rfl, Finset.prod_const_one, one_smul]
  refine congrArg (· • _) (Fintype.prod_of_injective f f.injective _ _ (fun r hr => ?_)
    fun r => ?_).symm
  · simp [interchange, (h r fun s hs => hr ⟨s, hs⟩).2.1]
  · refine Fintype.prod_of_injective f f.injective _ _ (fun s hs => ?_) fun s => ?_
    · simp [interchange, (h s fun s' hs' => hs ⟨s', hs'⟩).1]
    · simp only [f.lt_iff_lt, Function.comp_apply]

theorem monomial_nothing {Q : Type} [LinearOrder Q] [Fintype Q] :
    Grassmann.monomial (∅ : Finset Q) = 1 := by
  rw [Grassmann.monomial_eq_prod_θ (∅ : Finset Q) Finset.card_empty, List.ofFn_zero, List.prod_nil]

variable {Φ : TestField odd' H T σ (Option J)} {φ : TestField odd H T σ J} {i : ν → μ} {e : μ}
  {E : Space H T → ℂ} (h : Φ.Extends φ i e E) {f : Fin k ↪o Fin l}
  {y : Fin l → Placed n (Option ν) H} {x : Fin k → Placed n ν H}
  (hx : ∀ r, y (f r) = (x r).map some) (hn : ∀ r, (∀ s, f s ≠ r) → (y r).label = none)
include h hx hn

/-- **The sum over the components of all letters** is the sum over the components of the old
letters, where the test form is multiplied by the functions of the letters `e`. -/
theorem TestField.Extends.sum_components [Fintype σ] [Fintype J] {V : TestForm n H T → ℂ}
    (hV : ∀ j, Φ.lettersForm (fun r => (y r).map fun a => a.elim e i) j = 0 →
      V (Φ.lettersForm (fun r => (y r).map fun a => a.elim e i) j) = 0) :
    ∑ j', V (Φ.lettersForm (fun r => (y r).map fun a => a.elim e i) j') •
        Φ.coefficient (fun r => (y r).label.elim e i) j' =
      ∑ j, V (fun z => newWeight E (List.ofFn y) z • φ.lettersForm x j z) •
        φ.coefficient (fun r => (x r).label) j := by
  let u (j : Fin k → J) : Fin l → Option J := Function.extend f (some ∘ j) fun _ => none
  have h1 (j : Fin k → J) (s : Fin k) : u j (f s) = some (j s) := f.injective.extend_apply _ _ s
  have h2 (j : Fin k → J) {r : Fin l} (hr : ∀ s, f s ≠ r) : u j r = none :=
    Function.extend_apply' _ _ _ fun ⟨s, hs⟩ => hr s hs
  refine (Fintype.sum_of_injective u (fun j j' hj => funext fun s => Option.some_injective _
    ((h1 j s).symm.trans ((congrFun hj _).trans (h1 j' s)))) _ _ (fun j' hj' => ?_)
      fun j => ?_).symm
  · -- the component of an old letter is not `none`, and the component of `e` is `none`
    have h3 : ∃ r, Φ.fn ((y r).label.elim e i) (j' r) = 0 := by
      by_contra h0
      push Not at h0
      have h4 (s : Fin k) : ∃ j, j' (f s) = some j := by
        refine Option.ne_none_iff_exists'.mp fun h5 => h0 (f s) ?_
        rw [h5, hx]
        exact h.fn_none _
      choose j hj using h4
      refine hj' ⟨j, funext fun r => ?_⟩
      by_cases hr : ∃ s, f s = r
      · obtain ⟨s, rfl⟩ := hr
        rw [h1, hj]
      · push Not at hr
        have h5 := h0 r
        rw [hn r hr, Option.elim_none, h.fn_new] at h5
        rw [h2 j hr]
        rcases h6 : j' r with _ | j₀
        · rfl
        · exact (h5 (by rw [h6]; rfl)).elim
    obtain ⟨r, hr⟩ := h3
    rw [hV j' (Φ.lettersForm_zero _ (i := r) hr), zero_smul]
  · refine congrArg₂ (· • ·) (congrArg V (funext fun z => ?_)) ?_
    · have h3 {K ν : Type} {o : ν → Bool} {k : ℕ} (ψ : TestField o H T σ K)
          (x : Fin k → Placed n ν H) (c : Fin k → K) : partialPull (fun r => (x r).vertex)
            (ψ.differentials (fun r => (x r).label) c) = orderedProduct fun r => Grassmann.monomial
              ((ψ.forms (x r).label (c r)).map (directionsAt (x r).vertex)) := by
        refine (map_orderedProduct _ _).trans (congrArg orderedProduct (funext fun r => ?_))
        change partialPull _ (Grassmann.monomial ((ψ.forms _ _).map (directionsAt r))) = _
        rw [directionsAt_monomial, directionsAt_monomial, map_list_prod, List.map_ofFn]
        exact congrArg List.prod (congrArg List.ofFn (funext fun j => partialPull_θ _ _))
      have h4 := h3 Φ (fun r => (y r).map fun a => a.elim e i) (u j)
      rw [Wave.orderedProduct_scalars f _ (fun _ => 1) (fun r hr => by
        rw [h2 j hr, Placed.map, hn r hr, Option.elim_none, h.forms_new, Finset.map_empty, map_one,
          monomial_nothing]) fun _ => rfl, Finset.prod_const_one, one_smul] at h4
      have h5 : ∏ r, applyJet (y r).jet (Φ.fn ((y r).label.elim e i) (u j r)) (z (y r).vertex) =
          newWeight E (List.ofFn y) z *
            ∏ s, applyJet (x s).jet (φ.fn (x s).label (j s)) (z (x s).vertex) := by
        rw [newWeight, List.map_ofFn, List.prod_ofFn]
        refine (prod_split f (fun r hr => ?_) fun s => ?_).trans
          (congrArg _ (Finset.prod_congr rfl fun s _ => ?_))
        · rw [h2 j hr, Function.comp_apply, hn r hr, Option.elim_none, h.fn_new]
          rfl
        · rw [Function.comp_apply, hx]
          rfl
        · rw [h1, hx, Placed.map, Option.elim_some, h.fn_some]
      change _ • _ = (∏ r, applyJet (y r).jet (Φ.fn ((y r).label.elim e i) (u j r))
        (z (y r).vertex)) • partialPull (fun r => (y r).vertex) (Φ.differentials
          (fun r => (y r).label.elim e i) (u j))
      rw [h5, mul_smul, TestField.lettersForm, h3]
      refine congrArg _ (congrArg _
        (Eq.trans (congrArg orderedProduct (funext fun s => ?_)) h4.symm))
      simp only [Function.comp_apply, h1, hx, Placed.map, Option.elim_some, h.forms_some]
    · refine Eq.symm ((Koszul.collect_embedding f fun r hr => ?_).trans ?_)
      · simp only [h2 j hr, hn r hr, Option.elim_none, h.forms_new, h.params_new,
          Finset.card_empty, monomial_nothing, and_self]
      · simp only [TestField.coefficient, Function.comp_def, h1, hx, Placed.map, Option.elim_some,
          h.forms_some, h.params_some]

end Components

/-! ### Matchings which pair no letter `e` -/

/-- **A theory with one more letter `e`**, which is even and is not paired with the old letters
`i a` and with itself. Other letters of the bigger theory may be paired with `e`. -/
structure Enlarges (odd' : μ → Bool) (C' : Contraction n μ) (odd : ν → Bool) (C : Contraction n ν)
    (i : ν → μ) (e : μ) : Prop where
  ne : ∀ a, i a ≠ e
  odd_old : ∀ a, odd' (i a) = odd a
  odd_new : odd' e = false
  coeff_old : ∀ v a v' a', C'.coeff v (i a) v' (i a') = C.coeff v a v' a'
  onWall_old : ∀ v a v' a', C'.onWall v (i a) v' (i a') ↔ C.onWall v a v' a'
  coeff_new : ∀ v v' (a : Option ν),
    C'.coeff v e v' (a.elim e i) = 0 ∧ C'.coeff v (a.elim e i) v' e = 0

section Matchings

variable [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R] {C' : Contraction (n+1) μ}
  {C : Contraction (n+1) ν} {i : ν → μ} {e : μ} (hC : Enlarges odd' C' odd C i e)
  {Φ : TestField odd' H T σ (Option J)} {φ : TestField odd H T σ J} {E : Space H T → ℂ}
  (hΦ : Φ.Extends φ i e E) {V : GraphFunction (n+1) H T} (hV : V.Linear)
include hC hΦ hV

/-- **The letters `e` are evaluated on `E`.** Only the matchings with a free old letter are
counted. The letters `f r` are old letters with the labels `a r`, and all others are letters `e`. -/
theorem matchingSum_free {f : Fin k ↪o Fin l} {y : Fin l → Placed (n+1) (Option ν) H}
    {a : Fin k → ν} (ha : ∀ r, (y (f r)).label = some (a r))
    (hn : ∀ r, (∀ s, f s ≠ r) → (y r).label = none) (ℏ b : R) :
    matchingSum Φ C' V (· ≠ e) ℏ b (fun r => (y r).map fun a => a.elim e i) =
      matchingSum φ C (fun m s r E' q b => V m s r E' q fun z =>
        newWeight E (List.ofFn y) z • b z) (fun _ => True) ℏ b
          fun r => ⟨(y (f r)).vertex, a r, (y (f r)).jet⟩ := by
  let x (r : Fin k) : Placed (n+1) ν H := ⟨(y (f r)).vertex, a r, (y (f r)).jet⟩
  let x' (r : Fin l) : Placed (n+1) μ H := (y r).map fun a => a.elim e i
  have hx (r : Fin k) : (x' (f r)).label = i (a r) := by simp only [x', Placed.map, ha]; rfl
  have hn' (r : Fin l) (hr : ∀ s, f s ≠ r) : (x' r).label = e := by
    simp only [x', Placed.map, hn r hr]
    rfl
  refine (Fintype.sum_of_injective (extend (w := fun r => (x' r).vertex) f) (extend_injective f)
    _ _ (fun p hp => ?_) fun q => ?_).symm
  · -- a letter `e` is paired
    have h1 : ∃ c ∈ p.val, ∃ r ∈ ends c, ∀ s, f s ≠ r := by
      by_contra h1
      push Not at h1
      exact hp (extend_surjective f p h1)
    obtain ⟨c, hc, r, hr, h2⟩ := h1
    have h3 : C'.pairing x' c = 0 := by
      refine ite_eq_left_iff.mpr fun _ => ?_
      rcases Finset.mem_insert.mp hr with rfl | hr
      · rw [hn' _ h2]
        exact (hC.coeff_new _ _ _).1
      · rw [Finset.mem_singleton] at hr
        subst hr
        rw [hn' _ h2]
        exact (hC.coeff_new _ _ _).2
    rw [matchingTerm, wickFactor, Finset.prod_eq_zero hc h3, mul_zero, zero_smul, ite_self,
      zero_tmul]
  · have h1 : oddPlaces odd' (fun r => (x' r).label) = (oddPlaces odd a).map f.toEmbedding := by
      ext r
      simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        RelEmbedding.coe_toEmbedding]
      refine ⟨fun h1 => ?_, ?_⟩
      · by_cases hr : ∃ s, f s = r
        · obtain ⟨s, rfl⟩ := hr
          exact ⟨s, by rwa [hx, hC.odd_old] at h1, rfl⟩
        · rw [hn' r fun s hs => hr ⟨s, hs⟩, hC.odd_new] at h1
          exact (Bool.false_ne_true h1).elim
      · rintro ⟨s, hs, rfl⟩
        rwa [hx, hC.odd_old]
    have h2 (c : Edge k) : C'.pairing x' (embedEdge f c) = C.pairing x c := by
      refine if_congr f.injective.eq_iff rfl ?_
      refine Eq.trans ?_ (hC.coeff_old _ _ _ _)
      rw [← hx, ← hx]
      rfl
    have h3 : (∃ r, (x' (freeLabel (extend f q) r)).label ≠ e) ↔
        ∃ _ : Fin (unused q).card, True := by
      refine ⟨fun ⟨r, hr⟩ => ?_, fun ⟨r, _⟩ => ⟨free f q r, ?_⟩⟩
      · by_contra h4
        refine hr (hn' _ fun s hs => h4 ?_)
        obtain ⟨j, -⟩ := freeLabel_surj q ((extend_unused f q s).mp (hs ▸ freeLabel_mem _ r))
        exact ⟨j, trivial⟩
      · rw [free_apply, hx]
        exact hC.ne _
    have h4 : wickFactor (oddPlaces odd' fun r => (x' r).label) (C'.pairing x') (extend f q) =
      wickFactor (oddPlaces odd fun r => (x r).label) (C.pairing x) q := extend_factor f q h1 h2
    change matchingTerm φ C _ _ ℏ b x q = matchingTerm Φ C' V _ ℏ b x' (extend f q)
    unfold matchingTerm
    rw [h4]
    refine congrArg₂ (· ⊗ₜ[ℂ] ·) ?_ (congrArg (fun c => ℏ ^ loops (n+1) c * b) (extend_card f q))
    split_ifs with h5 h6 h6
    · obtain ⟨r₀, hr₀⟩ := h6
      refine congrArg _ (Eq.symm ?_)
      rw [graphTerm_congr Φ C' V x' (f' := freeLabel (extend f q))
        (L' := fun r => embedEdge f (label q r)) (by rw [label_extend, List.map_ofFn]; rfl) rfl]
      have h7 : newWeight E (List.ofFn (y ∘ freeLabel (extend f q))) =
          newWeight E (List.ofFn y) := by
        funext z
        rw [newWeight, newWeight, List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn]
        exact prod_free f q (fun r => (y r).label.elim (applyJet (y r).jet E (z (y r).vertex))
          fun _ => 1) fun s => by rw [ha]; rfl
      refine (hΦ.sum_components (f := free f q) (y := y ∘ freeLabel (extend f q))
        (x := x ∘ freeLabel q) (fun r => ?_) (fun r hr => ?_) (V := fun b => onMonomials (fun q' =>
          V _ _ _ _ (monomialWord q') b) _) fun j hj => ?_).trans ?_
      · rw [Function.comp_apply, free_apply]
        exact Placed.ext rfl (ha _) rfl
      · refine hn _ fun s hs => ?_
        obtain ⟨j, rfl⟩ := freeLabel_surj q ((extend_unused f q s).mp (hs ▸ freeLabel_mem _ r))
        exact hr j ((freeLabel (extend f q)).injective ((free_apply f q j).trans hs))
      · rw [onMonomials_eq]
        exact Finset.sum_eq_zero fun q' _ => (congrArg _ (hV.zero
          (Φ.lettersForm_test (x' ∘ freeLabel (extend f q)) r₀.pos j) hj)).trans (smul_zero _)
      · rw [h7]
        refine Finset.sum_congr rfl fun j _ => congrArg (· • _) (congrArg (fun E' : Finset _ =>
          onMonomials (fun q' => V _ _ _ E' (monomialWord q') _) _) (Finset.filter_congr
            fun c _ => Iff.trans ?_ (hC.onWall_old _ _ _ _)))
        rw [← hx, ← hx]
        rfl
    · exact (h6 (h3.mpr h5)).elim
    · exact (h5 (h3.mp h6)).elim
    · rfl

/-- **The letters `e` are evaluated on `E`**, for a list of letters. -/
theorem listSum_free (K : List (Placed (n+1) (Option ν) H)) (ℏ b : R) :
    listSum Φ C' V (· ≠ e) ℏ b (K.map (Placed.map fun a => a.elim e i)) =
      listSum φ C (fun m s r E' q b => V m s r E' q fun z => newWeight E K z • b z)
        (fun _ => True) ℏ b (oldLetters K) := by
  obtain ⟨k, f, a, ha, hn, hK⟩ := oldLetters_places K.get
  have h1 := matchingSum_free hC hΦ hV ha hn ℏ b
  rw [List.ofFn_get] at hK h1
  rw [hK, ← matchingSum_eq, ← h1, matchingSum_eq]
  refine congrArg _ ?_
  conv_lhs => rw [← List.ofFn_get K, List.map_ofFn]
  rfl

end Matchings

/-! ### The difference for two test fields -/

/-- **The difference of the sums for two test fields** `Φ` and `Φ₀`. If they agree on the letters
which are not in `o`, and `Φ₀` vanishes on the letters in `o`, the matchings with a free letter in
`o` are left. -/
theorem listSum_sub [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R] {Φ Φ₀ : TestField odd H T σ J}
    (C : Contraction (n+1) ν) {V : GraphFunction (n+1) H T} (hV : V.Linear) {o : ν → Prop}
    (h0 : ∀ a, o a → ∀ j, Φ₀.fn a j = 0) (h1 : ∀ a, ¬o a → Φ.fn a = Φ₀.fn a ∧
      Φ.forms a = Φ₀.forms a ∧ Φ.params a = Φ₀.params a) (ℏ b : R) (K : List (Placed (n+1) ν H)) :
    listSum Φ C V (fun _ => True) ℏ b K - listSum Φ₀ C V (fun _ => True) ℏ b K =
      listSum Φ C V o ℏ b K := by
  simp only [listSum, matchingSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold matchingTerm
  rw [← sub_tmul]
  refine congrArg (· ⊗ₜ[ℂ] _) ?_
  split_ifs with h h' h'
  · obtain ⟨i, hi⟩ := h'
    rw [graphTerm_zero Φ₀ C _ hV _ i (h0 _ hi), smul_zero, sub_zero]
  · push Not at h'
    refine sub_eq_zero.mpr (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
    have h2 (i) := h1 _ (h' i)
    have h3 : Φ.lettersForm (K.get ∘ freeLabel p) j = Φ₀.lettersForm (K.get ∘ freeLabel p) j := by
      funext z
      simp only [TestField.lettersForm, TestField.differentials, Function.comp_apply, (h2 _).1,
        (h2 _).2.1]
    have h4 : Φ.coefficient (fun i => ((K.get ∘ freeLabel p) i).label) j =
        Φ₀.coefficient (fun i => ((K.get ∘ freeLabel p) i).label) j := by
      simp only [TestField.coefficient, Function.comp_apply, (h2 _).2.1, (h2 _).2.2]
    rw [h3, h4]
  · exact (h ⟨h'.choose, trivial⟩).elim
  · exact sub_zero 0

end HTProof.Pairing
end
