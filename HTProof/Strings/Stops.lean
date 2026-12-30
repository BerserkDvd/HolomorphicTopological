module

public import HTProof.Strings.IndexLines
public import HTProof.Strings.SurfaceGenus
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Words with stops

Layer A of `SPEC.md`, for statement M9 of section 8: no graph and no field appears here. Let `π` be a permutation of a
finite set `X`, the letters. It maps each letter to the next one of its word, so the words are the cycles of `π`. Let
`S` be a set of letters, the **stops**. In M9 these are the letters whose rows have a type of which there is
only one index. Two permutations are the same **up to the stops** (`SameUpToStops`), if they differ only for letters
whose next letter is a stop. Then the words are cut into pieces at the stops, and only the order of the pieces is
changed.

* `exists_cut`: there is a permutation, the same up to the stops, such that every word has at most one stop
  (`OneStop`). So each piece becomes a word of its own. By `SameUpToStops.eq` there is only one (`cut`).
* `exists_join`: there is a permutation, the same up to the stops, such that all stops are in one word.
* `card_constant`: the number of the functions on the letters with `n` values, which are constant along the words and
  zero at the stops, is `n^b` for `b` words without stops. So this number `b` is the same for permutations which are the
  same up to the stops (`SameUpToStops.withoutStop`).
* `cycleCount_sub_one`: the number of all words minus one, written with `b`, with the number of the stops and with the
  number of the words with stops.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Equiv (Perm)
open scoped Classical

/-! ## Permutations which are the same up to the stops -/

section General

variable {X : Type} (S : X → Prop) (π π' : Perm X)

/-- **Every word has at most one stop.** -/
def OneStop : Prop := ∀ s s', S s → S s' → (Quot.mk _ s : Quot fun x y => y = π x) = Quot.mk _ s' → s = s'

/-- **All stops are in one word.** -/
def Joined : Prop := ∀ s s', S s → S s' → (Quot.mk _ s : Quot fun x y => y = π x) = Quot.mk _ s'

/-- **The permutations are the same up to the stops**: they agree at every letter whose next letter is not a stop. -/
def SameUpToStops : Prop := ∀ s, ¬S (π s) → π' s = π s

variable {S π π'}

/-- A letter and the next one are in the same word. -/
theorem mk_next (π : Perm X) (x : X) : (Quot.mk _ (π x) : Quot fun x y => y = π x) = Quot.mk _ x :=
  (Quot.sound (r := fun x y => y = π x) rfl).symm

theorem SameUpToStops.refl (S : X → Prop) (π : Perm X) : SameUpToStops S π π := fun _ _ => rfl

/-- The next letter is a stop for both permutations or for none. -/
theorem SameUpToStops.stop_iff (h : SameUpToStops S π π') (s : X) : S (π' s) ↔ S (π s) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · by_contra h2
    exact h2 (h s h2 ▸ h1)
  · by_contra h2
    let t := π.symm (π' s)
    have h3 : π t = π' s := π.apply_symm_apply _
    have h4 : t = s := π'.injective ((h t (h3 ▸ h2)).trans h3)
    exact h2 (by rw [← h3, h4]; exact h1)

theorem SameUpToStops.symm (h : SameUpToStops S π π') : SameUpToStops S π' π := fun s hs =>
  (h s fun h1 => hs ((h.stop_iff s).mpr h1)).symm

theorem SameUpToStops.trans {π'' : Perm X} (h : SameUpToStops S π π') (h' : SameUpToStops S π' π'') :
    SameUpToStops S π π'' := fun s hs => (h' s fun h1 => hs ((h.stop_iff s).mp h1)).trans (h s hs)

/-- A permutation which moves only stops changes `π` only up to the stops. -/
theorem sameUpToStops_mul {C : Perm X} (hC : ∀ x, ¬S x → C x = x) : SameUpToStops S π (C * π) := fun _ hs => hC _ hs

variable [Finite X]

/-- **The pieces stay together.** If every word of `π` has at most one stop, the letters of the word of a stop `a` are
again in the word of `a` for every permutation which is the same up to the stops. -/
theorem OneStop.mk_eq (h1 : OneStop S π) (h : SameUpToStops S π π') {a y : X} (ha : S a)
    (hy : (Quot.mk _ y : Quot fun x y => y = π x) = Quot.mk _ a) :
    (Quot.mk _ y : Quot fun x y => y = π' x) = Quot.mk _ a := by
  have h2 (n : ℕ) : (Quot.mk _ (π^[n] a) : Quot fun x y => y = π x) = Quot.mk _ a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', mk_next, ih]
  have h3 (n : ℕ) : (Quot.mk _ (π^[n] a) : Quot fun x y => y = π' x) = Quot.mk _ a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      by_cases hs : S (π^[n + 1] a)
      · rw [h1 _ _ hs ha (h2 (n + 1))]
      · rw [Function.iterate_succ_apply'] at hs ⊢
        rw [← ih, ← h _ hs]
        exact mk_next π' _
  -- every letter of the word of `a` is reached from `a`
  have h4 : ∃ n : ℕ, π^[n] a = y := by
    have h5 : (∃ n : ℕ, π^[n] a = y) = ∃ n : ℕ, π^[n] a = a :=
      congrArg (Quot.lift (fun x => ∃ n : ℕ, π^[n] a = x) fun x x' hx => propext (by
        rw [hx]
        refine ⟨fun ⟨n, hn⟩ => ⟨n + 1, by rw [Function.iterate_succ_apply', hn]⟩, fun ⟨n, hn⟩ => ?_⟩
        refine ⟨n + (orderOf π - 1), ?_⟩
        have h6 := orderOf_pos π
        refine π.injective ?_
        rw [← Function.iterate_succ_apply' (f := π), show (n + (orderOf π - 1)).succ = orderOf π + n by omega,
          Function.iterate_add_apply, hn, Perm.iterate_eq_pow, pow_orderOf_eq_one, Perm.one_apply])) hy
    exact h5.mpr ⟨0, rfl⟩
  obtain ⟨n, rfl⟩ := h4
  exact h3 n

/-- **There is at most one permutation with one stop in every word** among those which are the same up to the stops. -/
theorem SameUpToStops.eq (h : SameUpToStops S π π') (h1 : OneStop S π) (h2 : OneStop S π') : π' = π := by
  refine Equiv.ext fun s => ?_
  by_cases hs : S (π s)
  · refine h2 _ _ ((h.stop_iff s).mpr hs) hs ?_
    exact (mk_next π' s).trans (h1.mk_eq h hs (mk_next π s).symm)
  · exact h s hs

variable (S π) in
/-- **The words can be cut at the stops**, such that every word has at most one stop. -/
theorem exists_cut : ∃ π', SameUpToStops S π π' ∧ OneStop S π' := by
  -- before a stop `k` one goes back to the previous stop
  let R : Perm {s // S s} := Lines.next π.symm Subtype.val_injective
  let π' : Perm X := Perm.ofSubtype R * π
  let g : X → Option {s // S s} := Lines.first π.symm Subtype.val
  have hg (s) : g (π' s) = g s := by
    by_cases hs : S (π s)
    · have h1 : π' s = R ⟨π s, hs⟩ := Perm.ofSubtype_apply_of_mem R hs
      have h2 := Lines.first_next' π.symm (Subtype.val_injective (p := S)) ⟨π s, hs⟩
      rw [Equiv.symm_apply_apply] at h2
      rw [h1]
      exact (Lines.first_apply π.symm Subtype.val_injective _).trans h2.symm
    · have h1 : π' s = π s := Perm.ofSubtype_apply_of_not_mem R hs
      have h2 := Lines.first_step π.symm (Subtype.val_injective (p := S)) (x := π s) (by
        rintro ⟨k, hk⟩
        exact hs (hk ▸ k.2))
      rw [Equiv.symm_apply_apply] at h2
      rw [h1]
      exact h2.symm
  refine ⟨π', fun s hs => Perm.ofSubtype_apply_of_not_mem R hs, fun s s' hs hs' h => ?_⟩
  have h1 : g s = g s' := congrArg (Quot.lift g fun x y hxy => by rw [hxy, hg]) h
  have h2 (s) (hs : S s) : g s = some ⟨s, hs⟩ := Lines.first_apply π.symm Subtype.val_injective ⟨s, hs⟩
  rw [h2 s hs, h2 s' hs'] at h1
  exact congrArg Subtype.val (Option.some_injective _ h1)

variable (S π) in
/-- **The words cut at the stops.** -/
def cut : Perm X := (exists_cut S π).choose

theorem same_cut : SameUpToStops S π (cut S π) := (exists_cut S π).choose_spec.1

theorem oneStop_cut : OneStop S (cut S π) := (exists_cut S π).choose_spec.2

/-- The cut permutation is determined by its properties. -/
theorem SameUpToStops.cut_eq (h : SameUpToStops S π π') (h1 : OneStop S π') : cut S π = π' :=
  (h.symm.trans same_cut).eq h1 oneStop_cut

theorem OneStop.cut_eq (h : OneStop S π) : cut S π = π := (SameUpToStops.refl S π).cut_eq h

/-- Permutations which are the same up to the stops have the same pieces. -/
theorem SameUpToStops.cut_congr (h : SameUpToStops S π π') : cut S π = cut S π' :=
  (h.trans same_cut).cut_eq oneStop_cut

variable (S π) in
/-- **All words with stops can be joined to one word.** -/
theorem exists_join : ∃ π', SameUpToStops S π π' ∧ Joined S π' := by
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨C, hC, hC'⟩ := Finset.exists_cycleOn (Finset.univ.filter S)
  have hC1 (x) (hx : ¬S x) : C x = x := by
    by_contra h
    exact hx (Finset.mem_filter.mp (hC' (Perm.mem_support.mpr h))).2
  have h1 : SameUpToStops S (cut S π) (C * cut S π) := sameUpToStops_mul hC1
  refine ⟨C * cut S π, same_cut.trans h1, fun s s' hs hs' => ?_⟩
  -- one step of the cyclic permutation of the stops
  have h2 (a) (ha : S a) : (Quot.mk _ (C a) : Quot fun x y => y = (C * cut S π) x) = Quot.mk _ a := by
    let y := (cut S π).symm a
    have h3 : (Quot.mk _ y : Quot fun x y => y = cut S π x) = Quot.mk _ a :=
      Quot.sound (r := fun x y => y = cut S π x) ((cut S π).apply_symm_apply a).symm
    refine Eq.trans ?_ (oneStop_cut.mk_eq h1 ha h3)
    refine (Quot.sound (r := fun x y => y = (C * cut S π) x) ?_).symm
    exact (congrArg C ((cut S π).apply_symm_apply a)).symm
  obtain ⟨n, -, rfl⟩ := hC.exists_pow_eq (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩))
    (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ s', hs'⟩))
  clear hs'
  have h4 (n : ℕ) : S ((C ^ n) s) ∧ (Quot.mk _ s : Quot fun x y => y = (C * cut S π) x) = Quot.mk _ ((C ^ n) s) := by
    induction n with
    | zero => exact ⟨hs, rfl⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      refine ⟨?_, ih.2.trans (h2 _ ih.1).symm⟩
      have h5 := (hC.apply_mem_iff (x := (C ^ n) s)).mpr (Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ih.1⟩))
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp h5)).2
  exact (h4 n).2

end General

/-! ## Other names of the letters -/

section Renumber

variable {X Y : Type} {S : X → Prop} {π π' : Perm X} (ρ : X ≃ Y)

theorem mk_permCongr {x x' : X} : (Quot.mk _ (ρ x) : Quot fun x y => y = ρ.permCongr π x) = Quot.mk _ (ρ x') ↔
    (Quot.mk _ x : Quot fun x y => y = π x) = Quot.mk _ x' := by
  constructor
  · intro h
    have h1 := congrArg (Quot.map (rb := fun x y => y = π x) ρ.symm fun a b hab => by
      rw [hab, Equiv.permCongr_apply, Equiv.symm_apply_apply]) h
    change (Quot.mk _ (ρ.symm (ρ x)) : Quot _) = Quot.mk _ (ρ.symm (ρ x')) at h1
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
  · exact fun h => congrArg (Quot.map ρ fun a b hab => by
      rw [hab, Equiv.permCongr_apply, Equiv.symm_apply_apply]) h

theorem OneStop.permCongr (h : OneStop S π) : OneStop (S ∘ ρ.symm) (ρ.permCongr π) := fun s s' hs hs' h1 => by
  refine ρ.symm.injective (h _ _ hs hs' ((mk_permCongr ρ).mp ?_))
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem SameUpToStops.permCongr (h : SameUpToStops S π π') :
    SameUpToStops (S ∘ ρ.symm) (ρ.permCongr π) (ρ.permCongr π') := fun s hs => by
  rw [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hs
  rw [Equiv.permCongr_apply, Equiv.permCongr_apply, h _ hs]

theorem cut_permCongr [Finite X] [Finite Y] : cut (S ∘ ρ.symm) (ρ.permCongr π) = ρ.permCongr (cut S π) :=
  (same_cut.permCongr ρ).cut_eq (oneStop_cut.permCongr ρ)

end Renumber

/-! ## The numbers of the words -/

section Count

variable {k : ℕ} (S : Fin k → Prop) (π : Perm (Fin k))

/-- **The number of the words without stops.** -/
def withoutStop : ℕ := Nat.card {z : Quot fun x y => y = π x // ∀ s, Quot.mk _ s = z → ¬S s}

/-- **The number of the words with stops.** -/
def withStop : ℕ := Nat.card {z : Quot fun x y => y = π x // ¬∀ s, Quot.mk _ s = z → ¬S s}

/-- **The number of the stops.** -/
def stops : ℕ := Fintype.card {s // S s}

theorem withoutStop_add : withoutStop S π + withStop S π = cycleCount π := by
  rw [cycleCount_card, withoutStop, withStop, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _)

variable {S π}

/-- If every word has at most one stop, there are as many words with stops as stops. -/
theorem OneStop.withStop_eq (h : OneStop S π) : withStop S π = stops S := by
  rw [withStop, stops, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective (fun s : {s // S s} => (⟨Quot.mk _ s.1, fun h1 => h1 s.1 rfl s.2⟩ :
    {z : Quot fun x y => y = π x // ¬∀ s, Quot.mk _ s = z → ¬S s})) ⟨fun s s' h1 => ?_, fun z => ?_⟩)).symm
  · exact Subtype.ext (h _ _ s.2 s'.2 (congrArg Subtype.val h1))
  · obtain ⟨z, hz⟩ := z
    push Not at hz
    obtain ⟨s, rfl, hs⟩ := hz
    exact ⟨⟨s, hs⟩, rfl⟩

/-- If all stops are in one word, there is at most one word with stops. -/
theorem Joined.withStop_le (h : Joined S π) : withStop S π ≤ 1 := by
  have : Subsingleton {z : Quot fun x y => y = π x // ¬∀ s, Quot.mk _ s = z → ¬S s} := ⟨fun z z' => by
    obtain ⟨z, hz⟩ := z
    obtain ⟨z', hz'⟩ := z'
    push Not at hz hz'
    obtain ⟨s, rfl, hs⟩ := hz
    obtain ⟨s', rfl, hs'⟩ := hz'
    exact Subtype.ext (h s s' hs hs')⟩
  exact Finite.card_le_one_iff_subsingleton.mpr this

/-- There is a word with stops if and only if there is a stop. -/
theorem withStop_pos : 0 < withStop S π ↔ 0 < stops S := by
  rw [withStop, stops, Nat.card_pos_iff, Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨z, hz⟩, -⟩
    push Not at hz
    obtain ⟨s, -, hs⟩ := hz
    exact ⟨⟨s, hs⟩⟩
  · rintro ⟨s, hs⟩
    exact ⟨⟨⟨Quot.mk _ s, fun h => h s rfl hs⟩⟩, inferInstance⟩

/-- **The functions on the letters which are constant along the words and zero at the stops.** -/
theorem card_constant (S : Fin k → Prop) (π : Perm (Fin k)) (n : ℕ) :
    Fintype.card {c : Fin k → Fin (n + 1) // (∀ s, c (π s) = c s) ∧ ∀ s, S s → c s = 0} =
      (n + 1) ^ withoutStop S π := by
  let Z := {z : Quot fun x y => y = π x // ∀ s, Quot.mk _ s = z → ¬S s}
  have hc (c : {c : Fin k → Fin (n + 1) // (∀ s, c (π s) = c s) ∧ ∀ s, S s → c s = 0}) (x y : Fin k) (h : y = π x) :
      c.1 x = c.1 y := by rw [h, c.2.1]
  let e : {c : Fin k → Fin (n + 1) // (∀ s, c (π s) = c s) ∧ ∀ s, S s → c s = 0} ≃ (Z → Fin (n + 1)) :=
    { toFun := fun c z => Quot.lift c.1 (hc c) z.1
      invFun := fun g => ⟨fun x => if h : ∀ s, (Quot.mk _ s : Quot fun x y => y = π x) = Quot.mk _ x → ¬S s then
        g ⟨Quot.mk _ x, h⟩ else 0, fun s => by
          simp only [mk_next], fun s hs => dite_eq_right fun h => h s rfl hs⟩
      left_inv := fun c => by
        refine Subtype.ext (funext fun x => ?_)
        dsimp only
        split_ifs with h
        · rfl
        · push Not at h
          obtain ⟨s, hs, hs'⟩ := h
          have h1 : c.1 s = c.1 x := congrArg (Quot.lift c.1 (hc c)) hs
          rw [← h1, c.2.2 s hs']
      right_inv := fun g => by
        funext z
        obtain ⟨z, hz⟩ := z
        obtain ⟨x, rfl⟩ := Quot.exists_rep z
        exact dite_eq_left hz }
  have : Fintype Z := Fintype.ofFinite Z
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, withoutStop, Nat.card_eq_fintype_card]

/-- **The number of the words without stops** is the same for permutations which are the same up to the stops. -/
theorem SameUpToStops.withoutStop {π' : Perm (Fin k)} (h : SameUpToStops S π π') :
    Strings.withoutStop S π' = Strings.withoutStop S π := by
  refine Nat.pow_right_injective (le_refl 2) ?_
  refine (card_constant S π' 1).symm.trans (Eq.trans (Fintype.card_congr (Equiv.subtypeEquivRight fun c => ?_))
    (card_constant S π 1))
  refine and_congr_left fun h1 => forall_congr' fun s => ?_
  by_cases hs : S (π s)
  · rw [h1 _ hs, h1 _ ((h.stop_iff s).mpr hs)]
  · rw [h s hs]

/-- The numbers do not depend on the numbering of the letters. -/
theorem withStop_permCongr {k' : ℕ} (ρ : Fin k ≃ Fin k') :
    withStop (S ∘ ρ.symm) (ρ.permCongr π) = withStop S π := by
  have hn {k k' : ℕ} (S : Fin k → Prop) (π : Perm (Fin k)) (ρ : Fin k ≃ Fin k') :
      withStop S π ≤ withStop (S ∘ ρ.symm) (ρ.permCongr π) := by
    refine Nat.card_le_card_of_injective (fun z => (⟨Quot.map ρ (fun a b hab => by
      rw [hab, Equiv.permCongr_apply, Equiv.symm_apply_apply]) z.1, fun h => z.2 fun s hs hs' => ?_⟩ :
        {z : Quot fun x y => y = ρ.permCongr π x // ¬∀ s, Quot.mk _ s = z → ¬(S ∘ ρ.symm) s})) fun z z' h => ?_
    · refine h (ρ s) (congrArg (Quot.map ρ _) hs) ?_
      rwa [Function.comp_apply, Equiv.symm_apply_apply]
    · obtain ⟨z, hz⟩ := z
      obtain ⟨z', hz'⟩ := z'
      obtain ⟨x, rfl⟩ := Quot.exists_rep z
      obtain ⟨x', rfl⟩ := Quot.exists_rep z'
      exact Subtype.ext ((mk_permCongr ρ).mp (congrArg Subtype.val h))
  refine le_antisymm ?_ (hn S π ρ)
  refine (hn (S ∘ ρ.symm) (ρ.permCongr π) ρ.symm).trans_eq ?_
  congr 1
  · funext x
    simp
  · ext x
    simp

theorem stops_permCongr {k' : ℕ} (ρ : Fin k ≃ Fin k') : stops (S ∘ ρ.symm) = stops S :=
  Fintype.card_congr (ρ.symm.subtypeEquiv fun _ => Iff.rfl)

/-- **The number of all words.** Let at least one letter be given. All words with stops together count as one word, and
`withStop S π - 1` is what is missing. -/
theorem cycleCount_sub_one (hk : 0 < k) (S : Fin k → Prop) (π : Perm (Fin k)) :
    cycleCount π - 1 = (Strings.withoutStop S π + min (stops S) 1 - 1) + (withStop S π - 1) := by
  have h1 := withoutStop_add S π
  have h2 := withStop_pos (S := S) (π := π)
  have h3 : 0 < cycleCount π := by
    rw [cycleCount_card]
    have : Nonempty (Quot fun x y => y = π x) := ⟨Quot.mk _ ⟨0, hk⟩⟩
    exact Nat.card_pos
  omega

end Count

end HTProof.Strings
end
