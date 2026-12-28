module

public import HTProof.Fields.PinnedCouplings
public import HTProof.Fields.PlaneWaveWords

/-!
# The bracket of words with background letters

Layer F, for the proof of D1 for theories with a defect. For the `λ`-brackets see `PlaneWaves.lean`.
Let `F` be the theory `G` with additional background letters, which are even and not paired. Take
plane waves for the background fields. Then the bracket of `F` on words with background letters is a
number (`wordWeight`) times the `λ`-bracket of `G` on the words without them, at the momenta of the
background letters (`waveValue_wordBracket`). If one of the words has background letters only, the
bracket is zero (`wordBracket_background`).

The letters of the theory form a subword of the concatenated words (`reading_join`). A matching with
a nonzero product of pairings pairs only these letters, so it comes from a matching of the subword
(`Subword.extend`). The two matchings have the same graph and, since the background letters are
even, the same Wick factor (`Subword.extend_factor`).

The free letters are the free letters of the matching of the subword and all background letters. The
substitution replaces the jets of the background letters by numbers. So the total jet at a vertex
becomes the total jet of the letters of the theory plus the momentum of the vertex, and the operator
of the graph becomes the operator at these momenta (`dropJets_wickJet`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph MvPolynomial Koszul Lambda Operator
open scoped Classical

namespace Subword

variable {n l k : ℕ} {w : Fin l → Fin (n+1)} (e : Fin k ↪o Fin l)

/-- A matching of the letters of a subword, at the positions `e`, as a matching of the letters of
the word. -/
def extend (q : Matching (w ∘ e)) : Matching w :=
  ⟨q.val.map (embedEdge e).toEmbedding, (legal_embed w e q.val).mpr q.prop⟩

theorem extend_injective : Function.Injective (extend (w := w) e) := fun _ _ h =>
  Subtype.ext (Finset.map_injective (embedEdge e).toEmbedding
    (congrArg (fun a : Matching w => a.val) h))

/-- Every matching which pairs only letters of the subword comes from a matching of the subword. -/
theorem extend_surjective (p : Matching w) (hp : ∀ a ∈ p.val, ∀ i ∈ ends a, ∃ j, e j = i) :
    ∃ q, extend e q = p := by
  obtain ⟨s, _, hs⟩ := Finset.subset_map_iff.mp (show p.val ⊆ Finset.univ.map
      (embedEdge e).toEmbedding from fun a ha => by
    obtain ⟨i, hi⟩ := hp a ha (ofLex a).1 (by simp [ends])
    obtain ⟨j, hj⟩ := hp a ha (ofLex a).2 (by simp [ends])
    exact Finset.mem_map.mpr ⟨toLex (i, j), Finset.mem_univ _,
      congrArg₂ (fun i j => toLex (i, j)) hi hj⟩)
  exact ⟨⟨s, (legal_embed w e s).mp (hs ▸ p.prop)⟩, Subtype.ext hs.symm⟩

variable (q : Matching (w ∘ e))

theorem extend_card : q.val.card = (extend e q).val.card := (Finset.card_map _).symm

theorem extend_label (i : Fin q.val.card) :
    label (extend e q) (Fin.cast (extend_card e q) i) = embedEdge e (label q i) := by
  have h := Finset.orderEmbOfFin_unique (extend_card e q).symm
    (f := fun j => embedEdge e (label q j)) (fun j => Finset.mem_map.mpr ⟨_, label_mem q j, rfl⟩)
    ((embedEdge e).strictMono.comp (label q).strictMono)
  refine Eq.trans ?_ (congrFun h i).symm
  exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl

theorem extend_unused (j : Fin k) : e j ∈ unused (extend e q) ↔ j ∈ unused q := by
  simp only [unused, Finset.mem_filter, Finset.mem_univ, true_and, extend, Finset.forall_mem_map]
  exact forall_congr' fun a => forall_congr' fun _ => not_congr (ends_embed _ a j)

theorem extend_unused_new {i : Fin l} (hi : ∀ j, e j ≠ i) : i ∈ unused (extend e q) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha h => ?_⟩
  obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, _, hj⟩ := ends_preimage e b h
  exact hi j hj

/-- The positions of the free letters of a matching of the subword among all free letters. -/
def free : Fin (unused q).card ↪o Fin (unused (extend e q)).card :=
  OrderEmbedding.ofStrictMono
    (fun i => locate _ _ ((extend_unused e q _).mpr (freeLabel_mem q i))) fun i j hij => by
      apply (freeLabel (extend e q)).lt_iff_lt.mp
      rw [locate_apply, locate_apply]
      exact e.strictMono ((freeLabel q).strictMono hij)

theorem free_apply (i : Fin (unused q).card) :
    freeLabel (extend e q) (free e q i) = e (freeLabel q i) := locate_apply _ _ _

theorem extend_places (j : Fin k) :
    places (extend e q) (e j) = along (extend_card e q) (free e q) (places q j) := by
  apply (places (extend e q)).symm.injective
  rw [Equiv.symm_apply_apply]
  obtain ⟨i, rfl⟩ := (places q).symm.surjective j
  rw [Equiv.apply_symm_apply]
  rcases i with i | i | i
  exacts [(congrArg (fun a : Edge l => (ofLex a).1) (extend_label e q i)).symm,
    (congrArg (fun a : Edge l => (ofLex a).2) (extend_label e q i)).symm, (free_apply e q i).symm]

theorem extend_rank (j : Fin k) : rankOf (extend e q) (e j) =
    Fin.cast (congrArg (· + 1) (extend_card e q)) (rankOf q j) := by
  rw [rankOf, extend_places, rankOf]
  rcases places q j with i | i | i
  exacts [rfl, rfl, Fin.ext (extend_card e q).symm]

/-- If the other letters are even, the Wick factor is that of the matching of the subword. -/
theorem extend_factor {s : Finset (Fin l)} {s' : Finset (Fin k)} (hs : s = s'.map e.toEmbedding)
    {η : Edge l → ℂ} {η' : Edge k → ℂ} (hη : ∀ a, η (embedEdge e a) = η' a) :
    wickFactor s η (extend e q) = wickFactor s' η' q := by
  rw [wickFactor, wickFactor, signs, signs, hs]
  refine congrArg₂ _ ?_ ((Finset.prod_map _ _ _).trans (Finset.prod_congr rfl fun a _ => hη a))
  simp only [Finset.prod_map, RelEmbedding.coe_toEmbedding, grouped, extend_rank, e.lt_iff_lt,
    Fin.cast_lt_cast, Fin.cast_inj, Function.comp_apply]

/-- If the letters of the subword contribute one, the product over the free letters is the product
over all letters. -/
@[to_additive]
theorem prod_free {M : Type} [CommMonoid M] (g : Fin l → M) (hg : ∀ j, g (e j) = 1) :
    ∏ i, g (freeLabel (extend e q) i) = ∏ i, g i := by
  refine Fintype.prod_of_injective _ (freeLabel (extend e q)).injective _ _ (fun i hi => ?_)
    fun _ => rfl
  by_contra hn
  exact hi (freeLabel_surj _ (extend_unused_new e q fun j hj => hn (hj ▸ hg j)))

/-- A product over the letters of the word is the product of the factors of the other letters times
the product over the subword. -/
@[to_additive]
theorem prod_split {M : Type} [CommMonoid M] {f g : Fin l → M}
    (h : ∀ i, (∀ j, e j ≠ i) → f i = g i) (hg : ∀ j, g (e j) = 1) :
    ∏ i, f i = (∏ i, g i) * ∏ j, f (e j) := by
  rw [Fintype.prod_of_injective e e.injective (fun j => f (e j))
    (fun i => if ∃ j, e j = i then f i else 1) (fun i hi => ite_eq_right hi)
    fun j => (ite_eq_left ⟨j, rfl⟩).symm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with hi
  · obtain ⟨j, rfl⟩ := hi
    rw [hg, one_mul]
  · rw [h i fun j hj => hi ⟨j, hj⟩, mul_one]

end Subword

namespace Wave

open Subword

variable {ι ν S : Type} {n l k H T : ℕ} {c : ν → ι ⊕ S} {x : Fin l → ν} {b : Fin k → ι}

section Substitution

variable (B : Reading c x b) (m : S → Mom H)

theorem Reading.exists_place {i : Fin l} {d : ι} (h : c (x i) = .inl d) : ∃ j, B.place j = i := by
  by_contra hn
  obtain ⟨s, hs⟩ := B.new i fun j hj => hn ⟨j, hj⟩
  exact Sum.inl_ne_inr (h.symm.trans hs)

theorem Reading.momentum_old (j : Fin k) : letterMomentum c m (x (B.place j)) = 0 := by
  rw [letterMomentum, B.old, Sum.elim_inl]

theorem Reading.amplitude_old (a : S → ℂ) (j : Fin k) :
    letterAmplitude c a (x (B.place j)) = 1 := by rw [letterAmplitude, B.old, Sum.elim_inl]

/-- The substitution in a word with a polynomial in the derivatives of each letter. The background
letters give a number. -/
theorem dropJets_tensor (a : S → ℂ) (u : Fin l → MvPolynomial (Fin H) ℂ) :
    (∏ i, letterAmplitude c a (x i)) • dropJets B m (tensorJets u) =
      (∏ i, Sum.elim (fun _ => 1) (fun s => a s * eval (m s) (u i)) (c (x i))) •
        tensorJets (u ∘ B.place) := by
  rw [tensorJets, map_prod, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_prod,
    map_prod, ← Finset.prod_mul_distrib]
  refine (prod_split B.place (fun i hi => ?_) fun j => ?_).trans
    (congrArg _ (Finset.prod_congr rfl fun j _ => ?_))
  · obtain ⟨s, hs⟩ := B.new i hi
    rw [letterAmplitude, hs, Sum.elim_inr, Sum.elim_inr, map_mul, ← aeval_eq_eval]
    refine congrArg _ (DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (dropJets B m).comp
      (rename fun e => (i, e))) (g := (Algebra.ofId ℂ _).comp (aeval (m s))) fun e => ?_) (u i))
    rw [AlgHom.comp_apply, rename_X, dropJets_new B m hi, letterMomentum, hs, AlgHom.comp_apply,
      aeval_X]
    rfl
  · rw [B.old, Sum.elim_inl, map_one]
  · rw [B.amplitude_old, map_one, one_mul]
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (dropJets B m).comp
      (rename fun e => (B.place j, e))) (g := rename fun e => (j, e)) fun e => ?_) _
    rw [AlgHom.comp_apply, rename_X, dropJets_old, rename_X]

variable {w : Fin l → Fin (n+1)} (q : Matching (w ∘ B.place))

/-- The sum of the momenta of the background letters at a vertex. -/
def vertexMomentum (c : ν → ι ⊕ S) (m : S → Mom H) (w : Fin l → Fin (n+1)) (x : Fin l → ν)
    (z : Fin (n+1)) : Mom H := fun a => ∑ i, if w i = z then letterMomentum c m (x i) a else 0

/-- The total jet at a vertex becomes the total jet of the letters of the theory plus the momentum
of the vertex. -/
theorem dropJets_jetAt {v : Fin k → Fin (n+1)} (hv : ∀ j, w (B.place j) = v j) (z : Fin (n+1))
    (a : Fin H) : dropJets B m (jetAt w z a) =
      jetAt v z a + MvPolynomial.C (vertexMomentum c m w x z a) := by
  rw [jetAt, map_sum, vertexMomentum, map_sum, add_comm (jetAt v z a)]
  refine (sum_split B.place (fun i hi => ?_) fun j => ?_).trans
    (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
  · split
    exacts [dropJets_new B m hi a, by rw [map_zero, map_zero]]
  · rw [B.momentum_old, Pi.zero_apply, ite_self, map_zero]
  · rw [hv]
    split
    exacts [dropJets_old B m j a, map_zero _]

/-- The word of the free letters of `F`. Its body is the word of the free letters of `G`. -/
def Reading.free : Reading c (x ∘ freeLabel (extend B.place q)) (b ∘ freeLabel q) where
  place := Subword.free B.place q
  old j := (congrArg (fun i => c (x i)) (free_apply B.place q j)).trans (B.old _)
  new i hi := B.new _ fun j hj => by
    obtain ⟨j, rfl⟩ := freeLabel_surj q ((extend_unused B.place q j).mp (hj ▸ freeLabel_mem _ i))
    exact hi j ((freeLabel _).injective ((free_apply B.place q j).trans hj))

/-- The substitution commutes with sorting the letters into ends of edges and free letters. -/
theorem dropJets_arrange :
    (aeval (under _ fun z => dropJets (B.free q) m (X z))).comp (arrange (extend B.place q)) =
      ((rename (Prod.map (along (extend_card B.place q) (Equiv.refl _)) id)).comp
        (arrange q)).comp (dropJets B m) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, a⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, arrange, rename_X, aeval_X]
  by_cases h : ∃ j, B.place j = i
  · obtain ⟨j, rfl⟩ := h
    rw [dropJets_old, arrange, rename_X, rename_X, Prod.map_apply, extend_places]
    change _ = X (along (extend_card B.place q) (Equiv.refl _) (places q j), a)
    rcases places q j with i | i | i
    · rfl
    · rfl
    · change rename _ (dropJets (B.free q) m (X ((B.free q).place i, a))) = _
      rw [dropJets_old, rename_X]
      rfl
  · have hn (j) : B.place j ≠ i := fun hj => h ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := freeLabel_surj _ (extend_unused_new B.place q hn)
    rw [dropJets_new B m hn, Prod.map_apply, show places (extend B.place q) (freeLabel _ i) =
      .inr (.inr i) from (places _).apply_symm_apply (.inr (.inr i))]
    change rename _ (dropJets (B.free q) m (X (i, a))) = _
    rw [dropJets_new (B.free q) m fun j hj => hn (freeLabel q j)
      ((free_apply B.place q j).symm.trans (congrArg _ hj)), rename_C, arrange, rename_C, rename_C]
    rfl

/-- **The operator of a graph.** After the substitution of plane waves for the background letters it
is the operator at the momenta of the vertices. -/
theorem dropJets_wickJet (P : Jets (Fin l) H) :
    dropJets (B.free q) m (Pairing.wickJet (extend B.place q) T P) =
      Lambda.wickJet q (vertexMomentum c m w x) T (dropJets B m P) := by
  have hf := aeval_unique (dropJets (B.free q) m)
  have hm : vertexMomentum c m (freeOwner (extend B.place q)) (x ∘ freeLabel (extend B.place q)) =
      vertexMomentum c m w x := by
    funext z a
    exact sum_free B.place q (fun i => if w i = z then letterMomentum c m (x i) a else 0)
      fun j => by rw [B.momentum_old, Pi.zero_apply, ite_self]
  change dropJets _ m (applyI _ T _ (arrange _ P)) = act _ T _ _ (arrange q _)
  rw [hf, act_substitution _ (freeOwner q) (vertexMomentum c m w x) _ _ (fun z a => ?_)]
  · refine (congrArg _ (DFunLike.congr_fun (dropJets_arrange B m q) P)).trans ((act_along _
      (graph q) _ (freeOwner q) _ (extend_card B.place q) (Equiv.refl _) (fun i => ?_) (fun i => ?_)
      (fun _ => rfl) T _).trans (rename_id_apply _))
    · exact congrArg (fun a : Edge l => w (ofLex a).1) (extend_label B.place q i)
    · exact congrArg (fun a : Edge l => w (ofLex a).2) (extend_label B.place q i)
  · rw [← hf, dropJets_jetAt (B.free q) m (w := freeOwner (extend B.place q)) (v := freeOwner q)
      fun j => congrArg w (free_apply B.place q j), hm]

end Substitution

section Brackets

open JetWord

/-- The body of a concatenation of words is the concatenation of the bodies. -/
theorem reading_join {x : Fin (n+1) → JetWord ν H} {y : Fin (n+1) → JetWord ι H}
    (r : ∀ i, WordReading c (x i) (y i)) : ∃ B : Reading c (labels x) (labels y),
      JetWord.owner x ∘ B.place = JetWord.owner y ∧ jets x ∘ B.place = jets y := by
  let g (p : Places y) : Fin (size x) :=
    place x (ofLex p).1 ((r (ofLex p).1).reading.place (ofLex p).2)
  have hg : StrictMono g := fun _ _ h => (index x).symm.strictMono (by
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
    exacts [Sigma.Lex.left _ _ h, Sigma.Lex.right _ _ ((r _).reading.place.strictMono h)])
  refine ⟨⟨(index y).toOrderEmbedding.trans (OrderEmbedding.ofStrictMono g hg), fun j => ?_,
    fun i hi => ?_⟩, funext fun j => owner_place x _ _, funext fun j => ?_⟩
  · exact (congrArg c (labels_place x _ _)).trans ((r _).reading.old _)
  · obtain ⟨z, hz⟩ : ∃ z, JetWord.owner x i = z := ⟨_, rfl⟩
    obtain ⟨u, rfl⟩ := place_surj x hz
    obtain ⟨s, hs⟩ := (r z).reading.new u fun j hj => hi (place y z j) (by
      change g (index y ((index y).symm (toLex ⟨z, j⟩))) = _
      rw [OrderIso.apply_symm_apply]
      exact congrArg (place x z) hj)
    exact ⟨s, (congrArg c (labels_place x z u)).trans hs⟩
  · exact (jets_place x _ _).trans ((r _).jet_eq _).symm

/-- A product over the letters of a concatenation is the product over the words. -/
@[to_additive]
theorem prod_places {M : Type} [CommMonoid M] (x : Fin n → JetWord ν H)
    (g : ν → MvPolynomial (Fin H) ℂ → M) :
    ∏ j, g (labels x j) (jets x j) = ∏ i, ∏ j, g ((x i).label j) ((x i).jet j) := by
  rw [← Fintype.prod_sigma' fun i j => g ((x i).label j) ((x i).jet j)]
  exact Fintype.prod_equiv ((index x).toEquiv.trans ofLex) _ _ fun _ => rfl

theorem vertexMomentum_owner (x : Fin (n+1) → JetWord ν H) (m : S → Mom H) :
    vertexMomentum c m (JetWord.owner x) (labels x) = fun i => wordMomentum c m (x i) := by
  funext z a
  rw [wordMomentum, Finset.sum_apply]
  refine (Fintype.sum_of_injective (place x z) (place_strict x z).injective _ _
    (fun i hi => ite_eq_right fun h => hi (place_surj x h)) fun j => ?_).symm
  rw [owner_place, ite_eq_left rfl, labels_place]

variable {F : PairingData ν H T} {G : PairingData ι H T} {w : Fin l → Fin (n+1)}
  {R : Type} [Ring R] [Algebra ℂ R]

/-- The operator of a word. -/
def _root_.HTProof.Pairing.Operator.PairingData.operator {ι : Type} {H T : ℕ}
    (G : PairingData ι H T) (x : JetWord ι H) : Alg G.odd H :=
  (G.fields.letters x.label).realize (tensorJets x.jet)

section Values

variable {a : S → ℂ} {m : S → Mom H} {x : JetWord ν H}

/-- **The value of a word** whose background letters are plane waves. -/
theorem evaluate_operator (hb : Background F G c) {y : JetWord ι H} (r : WordReading c x y) :
    evaluate hb.odd_eq a m (F.operator x) =
      wordWeight c a m x • AddMonoidAlgebra.single (wordMomentum c m x) (G.operator y) := by
  refine (evaluate_realize G.odd hb.odd_eq r.reading a m (tensorJets x.jet)).trans ?_
  rw [← map_smul, dropJets_tensor, map_smul, ← AddMonoidAlgebra.smul_single,
    show x.jet ∘ r.reading.place = y.jet from funext fun j => (r.jet_eq j).symm]
  rfl

/-- The value of a word with background letters only. -/
theorem evaluate_scalar (hb : Background F G c) (hx : ∀ j, ∃ s, c (x.label j) = .inr s) :
    ∃ z : ℂ, evaluate hb.odd_eq a m (F.operator x) =
      AddMonoidAlgebra.single (wordMomentum c m x) (algebraMap ℂ _ z) := by
  let r : Reading c x.label (Fin.elim0 : Fin 0 → ι) :=
    ⟨OrderEmbedding.ofIsEmpty, fun j => j.elim0, fun i _ => hx i⟩
  obtain ⟨z, hz⟩ := MvPolynomial.C_surjective (R := ℂ) (Fin 0 × Fin H)
    (dropJets r m (tensorJets x.jet))
  refine ⟨(∏ i, letterAmplitude c a (x.label i)) * z,
    (evaluate_realize G.odd hb.odd_eq r a m (tensorJets x.jet)).trans ?_⟩
  refine congrArg (AddMonoidAlgebra.single _) ?_
  rw [← hz, MvPolynomial.C_apply, Letters.realize_monomial, smul_smul,
    Algebra.algebraMap_eq_smul_one]
  rfl

end Values

/-- The value of a word whose background letters are plane waves. -/
theorem waveValue_word (hb : Background F G c) (a : S → ℂ) (m : S → Mom H) {x : JetWord ν H}
    {y : JetWord ι H} (hr : Nonempty (WordReading c x y)) :
    waveValue hb.odd_eq a m (F.wordClass x) = wordWeight c a m x •
      waveClass G.odd H (AddMonoidAlgebra.single (wordMomentum c m x)
        ((G.fields.letters y.label).realize (tensorJets y.jet))) :=
  (waveValue_mk hb.odd_eq a m (F.operator x)).trans
    ((congrArg _ (evaluate_operator hb hr.some)).trans (map_smul _ _ _))

/-- A word with background letters only is a constant times a plane wave, so its value is zero. -/
theorem waveValue_background (hb : Background F G c) (a : S → ℂ) (m : S → Mom H) {x : JetWord ν H}
    (hx : ∀ j, ∃ s, c (x.label j) = .inr s) : waveValue hb.odd_eq a m (F.wordClass x) = 0 := by
  obtain ⟨z, hz⟩ := evaluate_scalar (a := a) (m := m) hb hx
  exact (waveValue_mk hb.odd_eq a m (F.operator x)).trans
    ((congrArg _ hz).trans (waveClass_scalar _ z))

theorem oddPlaces_reading (hb : Background F G c) (B : Reading c x b) :
    oddPlaces F.odd x = (oddPlaces G.odd b).map B.place.toEmbedding := by
  ext i
  simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    RelEmbedding.coe_toEmbedding, hb.odd_eq, parityOf]
  refine ⟨fun h => ?_, ?_⟩
  · rcases hc : c (x i) with d | s
    · obtain ⟨j, rfl⟩ := B.exists_place hc
      exact ⟨j, by rwa [B.old] at h, rfl⟩
    · exact (Bool.false_ne_true (by rwa [hc] at h)).elim
  · rintro ⟨j, hj, rfl⟩
    rwa [B.old]

/-- The Wick factor of a matching of the letters of `G`. -/
theorem factor_reading (hb : Background F G c) (B : Reading c x b) (q : Matching (w ∘ B.place)) :
    wickFactor (oddPlaces F.odd x) (F.fields.coeff x) (extend B.place q) =
      wickFactor (oddPlaces G.odd b) (G.fields.coeff b) q := by
  refine extend_factor B.place q (oddPlaces_reading hb B) fun e => ?_
  refine if_congr B.place.injective.eq_iff rfl ((hb.pair_eq _ _).trans ?_)
  change pairOf G.pair c (x (B.place _)) (x (B.place _)) = _
  rw [pairOf, B.old, B.old]
  rfl

/-- In a matching with a nonzero Wick factor all paired letters are letters of `G`. -/
theorem paired_old (hb : Background F G c) (p : Matching w)
    (hp : wickFactor (oddPlaces F.odd x) (F.fields.coeff x) p ≠ 0) {e : Edge l} (he : e ∈ p.val)
    {i : Fin l} (hi : i ∈ ends e) : ∃ d, c (x i) = .inl d := by
  have h := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp)) e he
  rw [Fields.coeff, ite_eq_right (p.prop.ordered e he).ne] at h
  replace h := (hb.pair_eq (x (ofLex e).1) (x (ofLex e).2)).symm.trans_ne h
  rw [pairOf] at h
  split at h
  · rename_i d d' h1 h2
    rw [ends, Finset.mem_insert, Finset.mem_singleton] at hi
    exact hi.elim (fun hi => ⟨d, hi ▸ h1⟩) fun hi => ⟨d', hi ▸ h2⟩
  · exact (h rfl).elim

/-- The bracket of words as a sum over matchings. -/
theorem wordBracket_sum (G : PairingData ι H T) (hd : 0 < H+T) (y : Fin (n+1) → JetWord ι H)
    (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h : R) :
    G.wordBracket hd y t r h = ∑ p : Matching (JetWord.owner y), ((diagonal (H+T) (n+1) *
        wickFactor (oddPlaces G.odd (labels y)) (G.fields.coeff (labels y)) p) •
      G.realizeClass (labels y ∘ freeLabel p) (jetClass _ _ (Pairing.wickJet p T
        (tensorJets (jets y))))) ⊗ₜ[ℂ]
          (h ^ loops (n+1) p.val.card * collect (degree G.odd ∘ y) t r Finset.univ) := by
  rw [PairingData.wordBracket, PairingData.gradedBracket_word]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PairingData.gradedOutput, PairingData.loopOutput, LoopPolynomial.times_tmul,
    LinearMap.rTensor_tmul, PairingData.output]
  split_ifs with hn
  · rw [one_pow, one_smul, map_smul]
  · congr 1
    by_cases hp : p.val.Nonempty ∧ (graph p).Laman H T
    · rw [PairingData.realizeClass_apply, remove_empty _ (Finset.card_eq_zero.mpr
        (Finset.not_nonempty_iff_eq_empty.mp fun hu => hn ⟨hp.1, hp.2, hu⟩)), map_zero, map_zero,
        smul_zero]
    · rw [PairingData.wickJet_off_laman p _ hp, map_zero, map_zero, map_zero, smul_zero]

/-- The operator of a graph with a vertex at which no letter is paired is zero. -/
theorem wickJet_isolated (hd : 0 < H+T) (p : Matching w) (z : Fin (n+1))
    (hz : ∀ e ∈ p.val, ∀ i ∈ ends e, w i ≠ z) (P : Jets (Fin l) H) :
    Pairing.wickJet p T P = 0 := by
  refine PairingData.wickJet_off_laman p P fun ⟨⟨e, he⟩, hl⟩ => ?_
  obtain ⟨f, hf, i, hi, h⟩ := exists_paired p (hl.connected hd (Finset.card_pos.mpr ⟨e, he⟩))
    (hz e he _ (Finset.mem_insert_self _ _)).symm
  exact hz f hf i hi h

theorem _root_.HTProof.Pairing.Operator.PairingData.unpaired_owner (G : PairingData ι H T)
    {x : Fin (n+1) → JetWord ι H} {v : Fin (n+1)} (hv : ∀ j, Unpaired G ((x v).label j))
    {i : Fin (JetWord.size x)} (hi : JetWord.owner x i = v) : Unpaired G (JetWord.labels x i) := by
  obtain ⟨j, rfl⟩ := place_surj x hi
  rw [labels_place]
  exact hv j

/-- The bracket of a tuple of words is zero if all letters of one word are unpaired. -/
theorem _root_.HTProof.Pairing.Operator.PairingData.wordBracket_unpaired (G : PairingData ι H T)
    {x : Fin (n+1) → JetWord ι H} {v : Fin (n+1)} (hv : ∀ j, Unpaired G ((x v).label j))
    (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h : R) (hd : 0 < H+T) :
    G.wordBracket hd x t r h = 0 := by
  rw [wordBracket_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hw : wickFactor (oddPlaces G.odd (labels x)) (G.fields.coeff (labels x)) p = 0
  · rw [hw, mul_zero, zero_smul, TensorProduct.zero_tmul]
  · rw [wickJet_isolated hd p v fun e he i hi hiv => hw (by
      rw [wickFactor, Finset.prod_eq_zero he ((G.unpaired_owner hv hiv).coeff_eq_zero e hi),
        mul_zero]), map_zero, map_zero, smul_zero, TensorProduct.zero_tmul]

/-- A bracket with a word of background letters only is zero, because they are unpaired. -/
theorem wordBracket_background (hb : Background F G c) (hd : 0 < H+T)
    (x : Fin (n+1) → JetWord ν H) (i : Fin (n+1)) (hi : ∀ j, ∃ s, c ((x i).label j) = .inr s)
    (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h : R) : F.wordBracket hd x t r h = 0 :=
  F.wordBracket_unpaired (fun j k => by
    obtain ⟨s, hs⟩ := hi j
    rw [hb.pair_eq, hb.pair_eq, pairOf, pairOf, hs]
    exact ⟨rfl, by cases c k <;> rfl⟩) t r h hd

/-- The value of the summand of a matching of the letters of `G`. -/
theorem evaluate_summand (hb : Background F G c) (a : S → ℂ) (m : S → Mom H) (B : Reading c x b)
    (q : Matching (w ∘ B.place)) (u : Fin l → MvPolynomial (Fin H) ℂ) :
    evaluate hb.odd_eq a m ((F.fields.letters (x ∘ freeLabel (extend B.place q))).realize
        (Pairing.wickJet (extend B.place q) T (tensorJets u))) =
      (∏ i, Sum.elim (fun _ => 1) (fun s => a s * eval (m s) (u i)) (c (x i))) •
        AddMonoidAlgebra.single (∑ i, letterMomentum c m (x i))
          ((freeLetters q (G.fields.letters b)).realize
            (Lambda.wickJet q (vertexMomentum c m w x) T (tensorJets (u ∘ B.place)))) := by
  have h := congrArg (fun P => (freeLetters q (G.fields.letters b)).realize
    (Lambda.wickJet q (vertexMomentum c m w x) T P)) (dropJets_tensor B m a u)
  simp only [map_smul] at h
  refine (evaluate_realize _ hb.odd_eq (B.free q) a m _).trans ?_
  rw [dropJets_wickJet, AddMonoidAlgebra.smul_single, ← h]
  exact congrArg₂ _ (sum_free B.place q (fun i => letterMomentum c m (x i)) (B.momentum_old m))
    (congrArg (· • _) (prod_free B.place q (fun i => letterAmplitude c a (x i))
      (B.amplitude_old a)))

/-- **The bracket of words with plane waves is the `λ`-bracket of the words.** -/
theorem waveValue_wordBracket (hb : Background F G c) (a : S → ℂ) (m : S → Mom H) (hd : 0 < H+T)
    (x : Fin (n+1) → JetWord ν H) (y : Fin (n+1) → JetWord ι H)
    (hr : ∀ i, Nonempty (WordReading c (x i) (y i))) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)
    (h : R) : (waveValue hb.odd_eq a m).rTensor R (F.wordBracket hd x t r h) =
      (∏ i, wordWeight c a m (x i)) •
        G.waveBracket y (fun i => wordMomentum c m (x i)) t r h := by
  obtain ⟨B, ho, hj⟩ := reading_join fun i => (hr i).some
  have hg : degree F.odd ∘ x = degree G.odd ∘ y := funext fun i =>
    (congrArg Finset.card (oddPlaces_reading hb (hr i).some.reading)).trans (Finset.card_map _)
  rw [wordBracket_sum, map_sum, PairingData.waveBracket, Finset.smul_sum, ← ho]
  symm
  refine Fintype.sum_of_injective (extend B.place) (extend_injective B.place) _ _
    (fun p hp => ?_) fun q => ?_
  · have hw : wickFactor (oddPlaces F.odd (labels x)) (F.fields.coeff (labels x)) p = 0 :=
      by_contra fun hw => hp (extend_surjective B.place p fun e he i hi =>
        (paired_old hb p hw he hi).elim fun _ => B.exists_place)
    rw [hw, mul_zero, zero_smul, TensorProduct.zero_tmul, map_zero]
  · rw [LinearMap.rTensor_tmul, map_smul, PairingData.realizeClass_apply, waveValue_mk,
      evaluate_summand hb a m B q, factor_reading hb B q, hj, vertexMomentum_owner, hg,
      ← extend_card, map_smul, TensorProduct.smul_tmul', Lambda.term_apply, one_pow, one_mul,
      ← AddMonoidAlgebra.smul_single, map_smul, smul_comm, sum_places x fun i _ =>
        letterMomentum c m i, prod_places x fun i p => Sum.elim (fun _ => 1)
          (fun s => a s * eval (m s) p) (c i)]
    rfl

end Brackets

end Wave
end HTProof.Pairing
end
