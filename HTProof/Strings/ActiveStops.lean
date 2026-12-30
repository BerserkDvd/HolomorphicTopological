module

public import HTProof.Strings.ActiveWords
public import HTProof.Strings.Stops

/-!
# Pieces of words with letters in pairs

Layer A of `SPEC.md`, for section 8: no graph and no field appears here. As in `ActiveWords.lean` some of the letters
are joined in pairs, and the words are divided into groups, such that the group `v` does not disconnect the other
groups. In addition some letters are stops, as in `Stops.lean`. The words with stops can be cut into pieces with one
stop each, or they can be joined.

Let `σ'` be a permutation for which the words with stops of the group `v` have only one stop each, and for which those
of every other group are joined to one word. Let `σ` be a permutation which is the same up to the stops, for example the
one for which they are joined in all groups.

* `Surface.card_active_stops_le`: if `n` words without stops and `m ≥ 1` words with stops of the group `v` have letters
  in pairs, for the permutation `σ'`, then `2 n + m ≤ 2 genus + Z`. Here the genus and the number `Z` of the boundary
  components with stops are those of `σ`.
* `withStop_le_lines`: `Z` is at most the number of the new words with stops plus the number of the closed index lines
  which consist of stops, if being a stop is constant along the index lines.

By `card_active_le` for `σ'` the number `n + m` is at most `genus' + 1`. The words without letters in pairs are boundary
components. This gives a lower bound for the number of the boundary components with stops of `σ'`, and with `count_eq`
an upper bound for the genus of `σ'`. -/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Equiv (Perm)
open Function

namespace Surface

open scoped Classical

variable {V K B : Type} {l : ℕ} [Fintype V] [Finite K] [Finite B] (e : Fin l ≃ V ⊕ V ⊕ K) {S : Fin l → Prop}
  {σ σ' : Perm (Fin l)}

omit [Fintype V] [Finite K] in
/-- Permutations which are the same up to the stops have the same boundary up to the stops. -/
theorem boundary_same (h : SameUpToStops S σ σ') : SameUpToStops S (boundary e σ) (boundary e σ') :=
  fun s hs => h (partner e s) hs

omit [Fintype V] [Finite K] in
/-- A word without letters in pairs is a boundary component. -/
theorem mk_of_boundary {a y : Fin l}
    (ha : ∀ x, (Quot.mk _ x : Quot fun x y => y = σ x) = Quot.mk _ a → partner e x = x)
    (h : (Quot.mk _ y : Quot fun x y => y = boundary e σ x) = Quot.mk _ a) :
    (Quot.mk _ y : Quot fun x y => y = σ x) = Quot.mk _ a := by
  let F : Fin l → Prop := fun t => (Quot.mk _ t : Quot fun x y => y = σ x) = Quot.mk _ a
  have h1 (t : Fin l) : F (boundary e σ t) = F t := propext (by
    change (Quot.mk _ (σ (partner e t)) : Quot fun x y => y = σ x) = _ ↔ _
    rw [mk_next]
    refine ⟨fun h2 => ?_, fun h2 => by rw [ha _ h2]; exact h2⟩
    have h3 := ha _ h2
    rw [partner_partner] at h3
    exact h3 ▸ h2)
  exact (congrArg (Quot.lift F fun x y hxy => by rw [hxy, h1]) h).mpr rfl

/-- **The bound for pieces of words with letters in pairs.** The words are divided into groups by a function `g` which
is constant on the words, and the groups are connected by the pairs. The two letters of a pair are in different groups,
and the groups other than `v` are connected by the pairs without a letter in `v` (`hv`). For `σ'` two stops of a group
other than `v` are in one word (`hj`), and two stops of the group `v` are in different words (`h1`). -/
theorem card_active_stops_le (g : Fin l → B) (hg : ∀ x, g (σ x) = g x) (hg' : ∀ x, g (σ' x) = g x)
    (hs : Surjective g) (hc : Nat.card (Quot (Joined e g)) = 1) (h : SameUpToStops S σ σ')
    (hp : ∀ x, partner e x ≠ x → g (partner e x) ≠ g x) (v : B)
    (hv : ∀ f : B → Prop, (∀ x, g x ≠ v → g (partner e x) ≠ v → f (g x) = f (g (partner e x))) →
      ∀ b b', b ≠ v → b' ≠ v → f b = f b')
    (hj : ∀ s s', S s → S s' → g s = g s' → g s ≠ v → (Quot.mk _ s : Quot fun x y => y = σ' x) = Quot.mk _ s')
    (h1 : ∀ s s', S s → S s' → g s = v → (Quot.mk _ s : Quot fun x y => y = σ' x) = Quot.mk _ s' → s = s')
    (hm : 0 < Nat.card {z : Quot fun x y => y = σ' x // (¬∀ x, Quot.mk _ x = z → ¬S x) ∧
      ∃ x, Quot.mk _ x = z ∧ g x = v ∧ partner e x ≠ x}) :
    2 * Nat.card {z : Quot fun x y => y = σ' x // (∀ x, Quot.mk _ x = z → ¬S x) ∧
        ∃ x, Quot.mk _ x = z ∧ g x = v ∧ partner e x ≠ x} +
      Nat.card {z : Quot fun x y => y = σ' x // (¬∀ x, Quot.mk _ x = z → ¬S x) ∧
        ∃ x, Quot.mk _ x = z ∧ g x = v ∧ partner e x ≠ x} ≤
      2 * genus e σ (Nat.card B) + withStop S (boundary e σ) := by
  let Act (z : Quot fun x y => y = σ' x) : Prop := ∃ x, Quot.mk _ x = z ∧ g x = v ∧ partner e x ≠ x
  have hgσ {x y : Fin l} (hxy : (Quot.mk _ x : Quot fun x y => y = σ x) = Quot.mk _ y) : g x = g y :=
    congrArg (Quot.lift g fun a b hab => by rw [hab, hg]) hxy
  have hgσ' {x y : Fin l} (hxy : (Quot.mk _ x : Quot fun x y => y = σ' x) = Quot.mk _ y) : g x = g y :=
    congrArg (Quot.lift g fun a b hab => by rw [hab, hg']) hxy
  -- a stop of the group `v` in a word with a letter in a pair
  obtain ⟨⟨_, h2, x₀, rfl, hx₀, hx₀'⟩⟩ := (Nat.card_pos_iff.mp hm).1
  push Not at h2
  obtain ⟨s₀, hs₀, hs₀'⟩ := h2
  have hv₀ : g s₀ = v := (hgσ' hs₀).trans hx₀
  have hA₀ : Act (Quot.mk _ s₀) := ⟨x₀, hs₀.symm, hx₀, hx₀'⟩
  have mem {π : Perm (Fin l)} {s : Fin l} (hs : S s) :
      ¬∀ t, (Quot.mk _ t : Quot fun x y => y = π x) = Quot.mk _ s → ¬S t := fun h => h s rfl hs
  -- the words with stops of `σ'` and `σ`
  have h3 : withStop S σ' + 1 ≤ withStop S σ + Nat.card {s // S s ∧ g s = v} := by
    rw [withStop, withStop, ← Finite.card_option, ← Nat.card_sum]
    have h4 (z : {z : Quot fun x y => y = σ' x // ¬∀ s, Quot.mk _ s = z → ¬S s}) :
        ∃ s, Quot.mk _ s = z.1 ∧ S s := by
      have h5 := z.2
      push Not at h5
      exact h5
    choose t ht ht' using h4
    let F (z : Option {z : Quot fun x y => y = σ' x // ¬∀ s, Quot.mk _ s = z → ¬S s}) :
        {z : Quot fun x y => y = σ x // ¬∀ s, Quot.mk _ s = z → ¬S s} ⊕ {s // S s ∧ g s = v} :=
      z.elim (.inl ⟨Quot.mk _ s₀, mem hs₀'⟩) fun z =>
        if hz : g (t z) = v then .inr ⟨t z, ht' z, hz⟩ else .inl ⟨Quot.mk _ (t z), mem (ht' z)⟩
    have F1 {z} (hz : g (t z) = v) : F (some z) = .inr ⟨t z, ht' z, hz⟩ := dite_eq_left hz
    have F2 {z} (hz : g (t z) ≠ v) : F (some z) = .inl ⟨Quot.mk _ (t z), mem (ht' z)⟩ := dite_eq_right hz
    have F0 {z} : F none ≠ F (some z) := fun h5 => by
      by_cases hz : g (t z) = v
      · rw [F1 hz] at h5
        exact Sum.inl_ne_inr h5
      · rw [F2 hz] at h5
        exact hz ((hgσ (congrArg Subtype.val (Sum.inl_injective h5))).symm.trans hv₀)
    refine Nat.card_le_card_of_injective F fun z z' h5 => ?_
    rcases z with _ | z <;> rcases z' with _ | z'
    · rfl
    · exact absurd h5 F0
    · exact absurd h5.symm F0
    · refine congrArg some (Subtype.ext ?_)
      by_cases hz : g (t z) = v <;> by_cases hz' : g (t z') = v
      · rw [F1 hz, F1 hz'] at h5
        have h6 : t z = t z' := congrArg Subtype.val (Sum.inr_injective h5)
        rw [← ht z, ← ht z', h6]
      · rw [F1 hz, F2 hz'] at h5
        exact absurd h5 Sum.inr_ne_inl
      · rw [F2 hz, F1 hz'] at h5
        exact absurd h5 Sum.inl_ne_inr
      · rw [F2 hz, F2 hz'] at h5
        rw [← ht z, ← ht z']
        exact hj _ _ (ht' z) (ht' z') (hgσ (congrArg Subtype.val (Sum.inl_injective h5))) hz
  -- the words without letters in pairs are boundary components
  have h4 : Nat.card {s // S s ∧ g s = v} + 1 ≤ withStop S (boundary e σ') +
      Nat.card {z : Quot fun x y => y = σ' x // (¬∀ x, Quot.mk _ x = z → ¬S x) ∧ Act z} := by
    rw [withStop, ← Finite.card_option, ← Nat.card_sum]
    let F (s : Option {s // S s ∧ g s = v}) :
        {z : Quot fun x y => y = boundary e σ' x // ¬∀ s, Quot.mk _ s = z → ¬S s} ⊕
          {z : Quot fun x y => y = σ' x // (¬∀ x, Quot.mk _ x = z → ¬S x) ∧ Act z} :=
      s.elim (.inl ⟨Quot.mk _ s₀, mem hs₀'⟩) fun s =>
        if hz : Act (Quot.mk _ s.1) then .inr ⟨Quot.mk _ s.1, mem s.2.1, hz⟩ else .inl ⟨Quot.mk _ s.1, mem s.2.1⟩
    have F1 {s : {s // S s ∧ g s = v}} (hz : Act (Quot.mk _ s.1)) :
        F (some s) = .inr ⟨Quot.mk _ s.1, mem s.2.1, hz⟩ := dite_eq_left hz
    have F2 {s : {s // S s ∧ g s = v}} (hz : ¬Act (Quot.mk _ s.1)) :
        F (some s) = .inl ⟨Quot.mk _ s.1, mem s.2.1⟩ := dite_eq_right hz
    have F3 {s : {s // S s ∧ g s = v}} (hz : ¬Act (Quot.mk _ s.1)) {y : Fin l}
        (hy : (Quot.mk _ y : Quot fun x y => y = boundary e σ' x) = Quot.mk _ s.1) :
        (Quot.mk _ y : Quot fun x y => y = σ' x) = Quot.mk _ s.1 := by
      refine mk_of_boundary e (fun x hx => ?_) hy
      by_contra h5
      exact hz ⟨x, hx, (hgσ' hx).trans s.2.2, h5⟩
    have F0 {s} : F none ≠ F (some s) := fun h5 => by
      by_cases hz : Act (Quot.mk _ s.1)
      · rw [F1 hz] at h5
        exact Sum.inl_ne_inr h5
      · rw [F2 hz] at h5
        refine hz ?_
        rw [← F3 hz (congrArg Subtype.val (Sum.inl_injective h5))]
        exact hA₀
    refine Nat.card_le_card_of_injective F fun s s' h5 => ?_
    rcases s with _ | s <;> rcases s' with _ | s'
    · rfl
    · exact absurd h5 F0
    · exact absurd h5.symm F0
    · refine congrArg some (Subtype.ext (h1 _ _ s.2.1 s'.2.1 s.2.2 ?_))
      by_cases hz : Act (Quot.mk _ s.1) <;> by_cases hz' : Act (Quot.mk _ s'.1)
      · rw [F1 hz, F1 hz'] at h5
        exact congrArg Subtype.val (Sum.inr_injective h5)
      · rw [F1 hz, F2 hz'] at h5
        exact absurd h5 Sum.inr_ne_inl
      · rw [F2 hz, F1 hz'] at h5
        exact absurd h5 Sum.inl_ne_inr
      · rw [F2 hz, F2 hz'] at h5
        exact F3 hz' (congrArg Subtype.val (Sum.inl_injective h5))
  -- the numbers of the words and of the boundary components
  have h5 : Nat.card {z // Act z} = Nat.card {z // (∀ x, Quot.mk _ x = z → ¬S x) ∧ Act z} +
      Nat.card {z // (¬∀ x, Quot.mk _ x = z → ¬S x) ∧ Act z} := by
    rw [← Nat.card_sum]
    refine Nat.card_congr (Equiv.symm ?_)
    exact ⟨Sum.elim (fun z => ⟨z.1, z.2.2⟩) fun z => ⟨z.1, z.2.2⟩,
      fun z => if hz : ∀ x, Quot.mk _ x = z.1 → ¬S x then .inl ⟨z.1, hz, z.2⟩ else .inr ⟨z.1, hz, z.2⟩, fun z => by
        rcases z with z | z
        · exact dite_eq_left z.2.1
        · exact dite_eq_right z.2.1, fun z => by
        dsimp only
        split_ifs <;> rfl⟩
  have h6 : Nat.card {z // Act z} ≤ genus e σ' (Nat.card B) + 1 := card_active_le e σ' g hg' hp v hv
  have h7 := count_eq e σ g hg hs hc
  have h8 := count_eq e σ' g hg' hs hc
  have h9 := withoutStop_add S σ
  have h10 := withoutStop_add S σ'
  have h11 := withoutStop_add S (boundary e σ)
  have h12 := withoutStop_add S (boundary e σ')
  rw [h.withoutStop] at h10
  rw [(boundary_same e h).withoutStop] at h12
  change 2 * Nat.card {z // (∀ x, Quot.mk _ x = z → ¬S x) ∧ Act z} +
    Nat.card {z // (¬∀ x, Quot.mk _ x = z → ¬S x) ∧ Act z} ≤ _
  omega

end Surface

/-! ## Boundary components with stops -/

/-- **The components with stops**, for index lines as in `IndexLines.lean`. Let the property of the letters to be a stop
be constant along the lines. A cycle of `φ` with a stop contains a remaining letter which is a stop, or it is a closed
line which consists of stops. -/
theorem withStop_le_lines {l k : ℕ} (φ : Perm (Fin l)) {f : Fin k → Fin l} (hf : Injective f) {S : Fin l → Prop}
    (hS : Lines.Constant φ f S) : withStop S φ ≤ withStop (S ∘ f) (Lines.next φ hf) +
      Nat.card {c : Lines.Closed φ hf // S c.1.out} := by
  have h1 (z : {z : Quot fun x y => y = φ x // ¬∀ s, Quot.mk _ s = z → ¬S s}) : ∃ s, Quot.mk _ s = z.1 ∧ S s := by
    have h := z.2
    push Not at h
    exact h
  choose t ht ht' using h1
  -- letters on the same line, and remaining letters of the same new word, are on the same cycle
  let L : Lines.Line φ f → Quot fun x y => y = φ x := Quot.lift (Quot.mk _) fun x y h => Quot.sound h.2
  let W : (Quot fun x y => y = Lines.next φ hf x) → Quot fun x y => y = φ x :=
    Quot.lift (fun k => Quot.mk _ (f k)) fun k k' h => by
      rw [h, ← mk_next φ (f k)]
      exact congrArg L (Lines.mk_next φ hf k)
  have h2 {x y : Fin l} (h : (Quot.mk _ x : Lines.Line φ f) = Quot.mk _ y) : S x = S y :=
    congrArg (Quot.lift S fun a b hab => by rw [hab.2, hS a hab.1]) h
  have h3 (z) {c : Lines.Line φ f} (hc : c = Quot.mk _ (t z)) : S c.out := by
    rw [h2 ((Quot.out_eq c).trans hc)]
    exact ht' z
  have h4 (z) {k : Fin k} (hk : Lines.last φ hf (Quot.mk _ (t z)) = some k) : S (f k) := by
    rw [h2 (Lines.mk_of_last φ hf hk)]
    exact ht' z
  let F (z : {z : Quot fun x y => y = φ x // ¬∀ s, Quot.mk _ s = z → ¬S s}) :
      {z : Quot fun x y => y = Lines.next φ hf x // ¬∀ s, Quot.mk _ s = z → ¬(S ∘ f) s} ⊕
        {c : Lines.Closed φ hf // S c.1.out} :=
    if h : ∃ k, Lines.last φ hf (Quot.mk _ (t z)) = some k then
      .inl ⟨Quot.mk _ h.choose, fun h' => h' _ rfl (h4 z h.choose_spec)⟩
    else .inr ⟨⟨Quot.mk _ (t z), Option.eq_none_iff_forall_ne_some.mpr fun k hk => h ⟨k, hk⟩⟩, h3 z rfl⟩
  have F1 {z} (h : ∃ k, Lines.last φ hf (Quot.mk _ (t z)) = some k) :
      F z = .inl ⟨Quot.mk _ h.choose, fun h' => h' _ rfl (h4 z h.choose_spec)⟩ := dite_eq_left h
  have F2 {z} (h : ¬∃ k, Lines.last φ hf (Quot.mk _ (t z)) = some k) :
      F z = .inr ⟨⟨Quot.mk _ (t z), Option.eq_none_iff_forall_ne_some.mpr fun k hk => h ⟨k, hk⟩⟩, h3 z rfl⟩ :=
    dite_eq_right h
  have F3 {z} (h : ∃ k, Lines.last φ hf (Quot.mk _ (t z)) = some k) : W (Quot.mk _ h.choose) = z.1 :=
    (congrArg L (Lines.mk_of_last φ hf h.choose_spec)).trans (ht z)
  rw [withStop, withStop, ← Nat.card_sum]
  refine Nat.card_le_card_of_injective F fun z z' h => Subtype.ext ?_
  by_cases hz : ∃ k, Lines.last φ hf (Quot.mk _ (t z)) = some k <;>
    by_cases hz' : ∃ k, Lines.last φ hf (Quot.mk _ (t z')) = some k
  · rw [F1 hz, F1 hz'] at h
    exact (F3 hz).symm.trans ((congrArg (fun z => W z.1) (Sum.inl_injective h)).trans (F3 hz'))
  · rw [F1 hz, F2 hz'] at h
    exact absurd h Sum.inl_ne_inr
  · rw [F2 hz, F1 hz'] at h
    exact absurd h Sum.inr_ne_inl
  · rw [F2 hz, F2 hz'] at h
    have h5 : (Quot.mk _ (t z) : Lines.Line φ f) = Quot.mk _ (t z') :=
      congrArg (fun c => c.1.1) (Sum.inr_injective h)
    rw [← ht z, ← ht z']
    exact congrArg L h5

end HTProof.Strings
end
