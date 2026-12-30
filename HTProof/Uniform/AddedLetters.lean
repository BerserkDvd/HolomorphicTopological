module

public import HTProof.Fields.PlaneWaveBulk
public import HTProof.Uniform.MatchingTerms

/-!
# Letters without a partner at the last vertex

Layer F, for statement M4 (c) of `SPEC.md`, section 8. Let the letters at the last vertex of a graph be those of a
product of words and after them those of another product `X` of words (`Added`). The matchings which do not contain
letters of `X` are the matchings for the first product alone. By `Added.gluedWords_extend` the term of such a matching
is the term for the first product, times `X`. So the genus, the closed index lines and the derivatives do not see `X`.

For this the last vertex has to be at the origin. Then the operators of the graphs do not contain the derivatives of the
remaining letters at this vertex (`Added.wickJet_extend`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Subword (extend extend_card extend_label extend_places extend_unused extend_unused_new free_apply)
open scoped Classical

variable {ι : Type} {odd : ι → Bool} {H : ℕ}

/-! ## Words for two lists of letters -/

section Traces

variable {u m N : ℕ}

/-- The words for two lists of letters side by side. -/
theorem traces_sideBySide (i : Fin (u + m) → ι) (σ : Perm (Fin u)) (π : Perm (Fin m)) (P : Jets (Fin u) H)
    (Q : Jets (Fin m) H) : traces odd H i (sideBySide σ π) (MvPolynomial.rename (Prod.map (Fin.castAdd m) id) P *
      MvPolynomial.rename (Prod.map (Fin.natAdd u) id) Q) =
        traces odd H (i ∘ Fin.castAdd m) σ P * traces odd H (i ∘ Fin.natAdd u) π Q := by
  induction P using MvPolynomial.induction_on' with
  | add P P' h h' => rw [map_add, add_mul, map_add, h, h', map_add, add_mul]
  | monomial p c =>
    induction Q using MvPolynomial.induction_on' with
    | add Q Q' h h' => rw [map_add, mul_add, map_add, h, h', map_add, mul_add]
    | monomial p' c' =>
      rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
        traces_monomial, traces_monomial, traces_monomial, smul_mul_smul_comm]
      refine congrArg (_ • ·) (Eq.trans ?_ (cycleProduct_sideBySide σ π (letterOdd odd H)
        (fun s => (i (Fin.castAdd m s), fun a => p (s, a))) fun s => (i (Fin.natAdd u s), fun a => p' (s, a))))
      have h1 : Function.Injective (Prod.map (Fin.castAdd m : Fin u → _) (id : Fin H → Fin H)) :=
        (Fin.castAdd_injective u m).prodMap Function.injective_id
      have h2 : Function.Injective (Prod.map (Fin.natAdd u : Fin m → _) (id : Fin H → Fin H)) :=
        (Fin.natAdd_injective m u).prodMap Function.injective_id
      have h3 (s : Fin u) (t : Fin m) : Fin.castAdd m s ≠ Fin.natAdd u t := (castAdd_lt_natAdd s t).ne
      refine congrArg (cycleProduct _ _) (funext fun s => congrArg (fun j => [j]) ?_)
      induction s using Fin.addCases with
      | left s =>
        rw [Fin.append_left]
        refine Prod.ext rfl (funext fun a => ?_)
        dsimp only
        rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range p' _ ?_, add_zero]
        · exact Finsupp.mapDomain_apply_of_injective h1 p (s, a)
        · rintro ⟨⟨t, b⟩, h⟩
          exact h3 s t (congrArg Prod.fst h).symm
      | right s =>
        rw [Fin.append_right]
        refine Prod.ext rfl (funext fun a => ?_)
        dsimp only
        rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range p _ ?_, zero_add]
        · exact Finsupp.mapDomain_apply_of_injective h2 p' (s, a)
        · rintro ⟨⟨t, b⟩, h⟩
          exact h3 t s (congrArg Prod.fst h)

/-- **The words for two lists of letters**, which are given by their places `f` and `g` among all letters. -/
theorem traces_split {f : Fin u → Fin N} {g : Fin m → Fin N} (hf : StrictMono f) (hg : StrictMono g)
    (hfg : ∀ i j, f i < g j) (hs : ∀ s, (∃ i, f i = s) ∨ ∃ j, g j = s) (i : Fin N → ι) {τ : Perm (Fin N)}
    {σ : Perm (Fin u)} {π : Perm (Fin m)} (h1 : ∀ s, τ (f s) = f (σ s)) (h2 : ∀ s, τ (g s) = g (π s))
    (P : Jets (Fin u) H) (Q : Jets (Fin m) H) :
    traces odd H i τ (MvPolynomial.rename (Prod.map f id) P * MvPolynomial.rename (Prod.map g id) Q) =
      traces odd H (i ∘ f) σ P * traces odd H (i ∘ g) π Q := by
  -- the places are the first and the last ones
  let B : Fin (u + m) ≃o Fin N := (append_strictMono hf hg hfg).orderIsoOfSurjective _ (append_surjective hs)
  obtain rfl : u + m = N := Fin.equiv_iff_eq.mp ⟨B.toEquiv⟩
  have hB1 : B = OrderIso.refl _ := Subsingleton.elim _ _
  have h3 (s : Fin u) : f s = Fin.castAdd m s :=
    (Fin.append_left f g s).symm.trans (congrArg (fun B : Fin (u + m) ≃o Fin (u + m) => B (Fin.castAdd m s)) hB1)
  have h4 (s : Fin m) : g s = Fin.natAdd u s :=
    (Fin.append_right f g s).symm.trans (congrArg (fun B : Fin (u + m) ≃o Fin (u + m) => B (Fin.natAdd u s)) hB1)
  obtain rfl : f = Fin.castAdd m := funext h3
  obtain rfl : g = Fin.natAdd u := funext h4
  rw [eq_sideBySide σ π h1 h2, traces_sideBySide]

end Traces

/-! ## The matchings without the added letters -/

variable {A R : Type} {q : Types ι A} [Ring R] [Algebra ℂ R] {T n k l m : ℕ} {G : PairingData ι H T}

/-- **Added letters.** The letters at the places `r` are at the last vertex and come after all others, whose places are
`e`. -/
structure Added (w : Fin l → Fin (n + 1)) (e : Fin k ↪o Fin l) (r : Fin m ↪o Fin l) : Prop where
  lt : ∀ i j, e i < r j
  cover : ∀ s, (∃ i, e i = s) ∨ ∃ j, r j = s
  last : ∀ j, w (r j) = Fin.last n

namespace Added

variable {w : Fin l → Fin (n + 1)} {e : Fin k ↪o Fin l} {r : Fin m ↪o Fin l} (h : Added w e r)
  (p : Matching (w ∘ e))
include h

/-- The added letters have no partner in a matching of the others. -/
theorem mem_unused (j : Fin m) : r j ∈ unused (extend e p) := extend_unused_new e p fun i => (h.lt i j).ne

/-- The number of an added letter among the remaining letters. -/
def place (j : Fin m) : Fin (unused (extend e p)).card := locate _ _ (h.mem_unused p j)

theorem place_apply (j : Fin m) : freeLabel (extend e p) (h.place p j) = r j := locate_apply _ _ _

theorem place_strict : StrictMono (h.place p) := fun i j hij => by
  apply (freeLabel (extend e p)).lt_iff_lt.mp
  rw [h.place_apply, h.place_apply]
  exact r.strictMono hij

theorem free_lt_place (i : Fin (unused p).card) (j : Fin m) : Subword.free e p i < h.place p j := by
  apply (freeLabel (extend e p)).lt_iff_lt.mp
  rw [free_apply, h.place_apply]
  exact h.lt _ _

/-- The remaining letters are those without the added letters and the added ones. -/
theorem free_cover (s : Fin (unused (extend e p)).card) :
    (∃ i, Subword.free e p i = s) ∨ ∃ j, h.place p j = s := by
  rcases h.cover (freeLabel (extend e p) s) with ⟨i, hi⟩ | ⟨j, hj⟩
  · obtain ⟨i, rfl⟩ := freeLabel_surj p ((extend_unused e p i).mp (hi ▸ freeLabel_mem _ s))
    exact .inl ⟨i, (freeLabel (extend e p)).injective ((free_apply e p i).trans hi)⟩
  · exact .inr ⟨j, (freeLabel (extend e p)).injective ((h.place_apply p j).trans hj)⟩

/-! ### The operator -/

/-- **The sign and the pairings do not change**, because the added letters are the last ones. -/
theorem wickFactor_extend (a : Fin l → ι) : wickFactor (oddPlaces G.odd a) (G.fields.coeff a) (extend e p) =
    wickFactor (oddPlaces G.odd (a ∘ e)) (G.fields.coeff (a ∘ e)) p := by
  have h1 {i j : Fin l} (hij : i < j) (hn : (∀ x, e x ≠ i) ∨ ∀ x, e x ≠ j) :
      grouped w i j ∧ grouped (rankOf (extend e p)) i j := by
    obtain ⟨y, rfl⟩ : ∃ y, r y = j := (h.cover j).resolve_left fun ⟨y, hy⟩ => by
      subst hy
      rcases hn with hn | hn
      · obtain ⟨x, rfl⟩ := (h.cover i).resolve_left fun ⟨x, hx⟩ => hn x hx
        exact (h.lt y x).not_gt hij
      · exact hn y rfl
    have h2 : rankOf (extend e p) (r y) = Fin.last _ := (Within.rank_last _ _).mpr (h.mem_unused p y)
    constructor
    · rcases (Fin.le_last (w i)).lt_or_eq with h3 | h3
      · exact .inl (by rwa [h.last])
      · exact .inr ⟨by rw [h.last, h3], hij⟩
    · rcases (Fin.le_last (rankOf (extend e p) i)).lt_or_eq with h3 | h3
      · exact .inl (by rwa [h2])
      · exact .inr ⟨by rw [h2, h3], hij⟩
  let s := oddPlaces G.odd a
  let s' := (oddPlaces G.odd (a ∘ e)).map e.toEmbedding
  let g (i j : Fin l) : ℂ :=
    if i < j then Koszul.flip (grouped w i j) (grouped (rankOf (extend e p)) i j) else 1
  have h2 : s' ⊆ s := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    simpa [s, oddPlaces] using hy
  have h3 {x : Fin l} (hx : x ∈ s) (hn : x ∉ s') (y : Fin k) : e y ≠ x := by
    rintro rfl
    exact hn (Finset.mem_map.mpr ⟨y, by simpa [s, oddPlaces] using hx, rfl⟩)
  have h4 {i j : Fin l} (hn : (∀ x, e x ≠ i) ∨ ∀ x, e x ≠ j) : g i j = 1 := by
    by_cases hij : i < j
    · have h5 := h1 hij hn
      exact (ite_eq_left hij).trans (ite_eq_left (iff_of_true h5.1 h5.2))
    · exact ite_eq_right hij
  have h5 : signs s (grouped w) (grouped (rankOf (extend e p))) =
      signs s' (grouped w) (grouped (rankOf (extend e p))) := by
    refine ((Finset.prod_subset h2 fun x hx hn => Finset.prod_eq_one fun y _ =>
      h4 (.inl (h3 hx hn))).symm.trans (Finset.prod_congr rfl fun x _ => ?_))
    exact (Finset.prod_subset h2 fun y hy hn => h4 (.inr (h3 hy hn))).symm
  rw [wickFactor, h5]
  refine Subword.extend_factor e p rfl fun f => ?_
  simp [Fields.coeff, embedEdge]

theorem places_added (j : Fin m) : places (extend e p) (r j) = .inr (.inr (h.place p j)) := by
  rw [← h.place_apply p j]
  exact places_free _ _

/-- **The operator of the graph does not contain the derivatives of the added letters.** -/
theorem wickJet_extend (P : Jets (Fin k) H) (Q : Jets (Fin m) H) :
    wickJet (extend e p) T (MvPolynomial.rename (Prod.map e id) P * MvPolynomial.rename (Prod.map r id) Q) =
      MvPolynomial.rename (Prod.map (Subword.free e p) id) (wickJet p T P) *
        MvPolynomial.rename (Prod.map (h.place p) id) Q := by
  have h1 : arrange (extend e p) (MvPolynomial.rename (Prod.map e id) P) =
      MvPolynomial.rename (Prod.map (along (extend_card e p) (Subword.free e p).toEmbedding) id) (arrange p P) := by
    rw [arrange, arrange, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    refine congrArg (fun f => MvPolynomial.rename f P) (funext fun x => Prod.ext ?_ rfl)
    exact extend_places e p x.1
  have h2 : arrange (extend e p) (MvPolynomial.rename (Prod.map r id) Q) =
      MvPolynomial.rename (fun i => (.inr (.inr i.1), i.2)) (MvPolynomial.rename (Prod.map (h.place p) id) Q) := by
    rw [arrange, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    refine congrArg (fun f => MvPolynomial.rename f Q) (funext fun x => Prod.ext ?_ rfl)
    exact h.places_added p x.1
  change applyI _ T _ (arrange _ _) = MvPolynomial.rename _ (applyI _ T _ (arrange _ _)) * _
  rw [map_mul, h1, h2, mul_comm, applyI_free, mul_comm]
  refine congrArg (· * _) (applyI_extend (graph p) (graph (extend e p)) (freeOwner p) (freeOwner (extend e p))
    (extend_card e p) (Subword.free e p).toEmbedding (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i hi => ?_) T _)
  · exact congrArg (fun f : Edge l => w (ofLex f).1) (extend_label e p i)
  · exact congrArg (fun f : Edge l => w (ofLex f).2) (extend_label e p i)
  · exact congrArg w (free_apply e p i)
  · obtain ⟨j, rfl⟩ := (h.free_cover p i).resolve_left hi
    exact (congrArg w (h.place_apply p j)).trans (h.last j)

/-- The operator with the signs and the pairings. -/
theorem operatorJet_extend (ε : ℂ) (a : Fin l → ι) (P : Jets (Fin k) H) (Q : Jets (Fin m) H) :
    operatorJet G ε a (extend e p)
      (MvPolynomial.rename (Prod.map e id) P * MvPolynomial.rename (Prod.map r id) Q) =
      MvPolynomial.rename (Prod.map (Subword.free e p) id) (operatorJet G ε (a ∘ e) p P) *
        MvPolynomial.rename (Prod.map (h.place p) id) Q := by
  rw [operatorJet_eq, operatorJet_eq, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, h.wickJet_extend, h.wickFactor_extend, ← extend_card, map_smul, map_smul, smul_mul_assoc,
    smul_mul_assoc]

/-! ### The surface -/

variable {σ : Perm (Fin l)} {σ' : Perm (Fin k)} {π : Perm (Fin m)} (h1 : ∀ i, σ (e i) = e (σ' i))
  (h2 : ∀ j, σ (r j) = r (π j))

theorem partner_added (j : Fin m) : Surface.partner (places (extend e p)) (r j) = r j := by
  refine (Surface.partner_eq_iff _).mpr ⟨h.place p j, ?_⟩
  exact h.place_apply p j

omit h in
theorem partner_extend (i : Fin k) :
    Surface.partner (places (extend e p)) (e i) = e (Surface.partner (places p) i) := by
  have h3 (y : Positions p) : Surface.flip _ _ (along (extend_card e p) (Subword.free e p) y) =
      along (extend_card e p) (Subword.free e p) (Surface.flip _ _ y) := by
    rcases y with y | y | y <;> rfl
  apply (places (extend e p)).injective
  rw [extend_places]
  simp only [Surface.partner, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [extend_places, h3]

include h1

/-- The boundary of the surface with the added letters. -/
theorem embeds_extend : Lines.Embeds (Surface.boundary (places (extend e p)) σ)
    (Surface.rest (places (extend e p))) (Surface.boundary (places p) σ') (Surface.rest (places p)) e :=
  Surface.embeds_boundary e.injective h1 (partner_extend p) fun s hs => by
    obtain ⟨j, rfl⟩ := (h.cover s).resolve_left hs
    exact h.partner_added p j

/-- The new words of the letters which are not added do not change. -/
theorem newWords_free (i : Fin (unused p).card) :
    newWords (extend e p) σ (Subword.free e p i) = Subword.free e p (newWords p σ' i) :=
  (h.embeds_extend p h1).next_map _ (Surface.rest_injective _) (free_apply e p i) (free_apply e p _)

include h2

omit h1 in
/-- The added words are new words. -/
theorem newWords_place (j : Fin m) : newWords (extend e p) σ (h.place p j) = h.place p (π j) := by
  refine Lines.next_eq _ ?_
  change Surface.boundary (places (extend e p)) σ (freeLabel (extend e p) (h.place p j)) =
    freeLabel (extend e p) (h.place p (π j))
  rw [h.place_apply, h.place_apply, Surface.boundary_apply, h.partner_added, h2]

/-- **The weight of the surface does not change.** -/
theorem surface_extend {a : Fin l → ι}
    (hc : Lines.Constant (Surface.boundary (places p) σ') (Surface.rest (places p)) (q.src ∘ a ∘ e)) :
    surface (extend e p) σ q a R = surface p σ' q (a ∘ e) R := by
  have hB : Function.Bijective (Fin.append e r) :=
    ⟨(append_strictMono e.strictMono r.strictMono h.lt).injective, append_surjective h.cover⟩
  have h3 : genus (extend e p) σ = genus p σ' := by
    refine Surface.genus_congr (n + 1) (cycleCount π) ?_ (cycleCount_split hB h1 h2)
      (cycleCount_split hB (h.embeds_extend p h1).step fun j => ?_)
    · rw [Fintype.card_fin, Fintype.card_fin, extend_card]
    · rw [Surface.boundary_apply, h.partner_added, h2]
  rw [surface, surface, h3]
  refine congrArg (fun y => (_ * y) ⊗ₜ[ℂ] (1 : R)) ?_
  refine (Fintype.prod_equiv ((h.embeds_extend p h1).closedEquiv (Surface.rest_injective _) (Surface.rest_injective _))
    _ _ fun c => ?_).symm
  refine congrArg (fun t => MvPolynomial.X (some t)) ?_
  exact ((h.embeds_extend p h1).closedEquiv_out (a := q.src ∘ a) (Surface.rest_injective _)
    (Surface.rest_injective _) hc c).symm

/-- **Added letters without a partner.** Let `X` be the words of the letters which are added at the last vertex, after
all others. The term of a matching which does not contain them is the term without them, times `X` from the right. -/
theorem gluedWords_extend (hq : Opposite q G) (ε : ℂ) {a : Fin l → ι} (hσ : q.Closed (a ∘ e) σ')
    (P : Jets (Fin k) H) (Q : Jets (Fin m) H) : gluedWords q R G ε a σ (extend e p)
      (MvPolynomial.rename (Prod.map e id) P * MvPolynomial.rename (Prod.map r id) Q) =
        (LinearMap.mulRight ℂ (traces G.odd H (a ∘ r) π Q)).rTensor _ (gluedWords q R G ε (a ∘ e) σ' p P) := by
  rw [gluedWords_apply, gluedWords_apply, h.operatorJet_extend, LinearMap.rTensor_tmul, LinearMap.mulRight_apply]
  by_cases h0 : ∏ f ∈ p.val, G.fields.coeff (a ∘ e) f = 0
  · rw [operatorJet_eq_zero ε h0]
    simp only [LinearMap.zero_apply, map_zero, zero_mul, zero_tmul]
  rw [h.surface_extend p h1 h2 (constant_of_coeff hq hσ h0), traces_split (Subword.free e p).strictMono
    (h.place_strict p) (h.free_lt_place p) (h.free_cover p) _ (h.newWords_free p h1) (h.newWords_place p h2)]
  have h3 : (a ∘ freeLabel (extend e p)) ∘ Subword.free e p = (a ∘ e) ∘ freeLabel p :=
    funext fun i => congrArg a (free_apply e p i)
  have h4 : (a ∘ freeLabel (extend e p)) ∘ h.place p = a ∘ r := funext fun j => congrArg a (h.place_apply p j)
  rw [h3, h4]

end Added

end HTProof.Uniform
end
