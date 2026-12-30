module

public import HTProof.Strings.Stops
public import HTProof.Strings.SurfaceMaps

/-!
# Words with stops: the words without stops, and words side by side

Layer A of `SPEC.md`, for statement M9 of section 8. This file continues `Stops.lean`. The letters are the elements of
a finite set, a permutation maps each letter to the next one of its word, and some letters are stops.

* `SameUpToStops.mk_iff`: a word without stops has the same letters for all permutations which are the same up to the
  stops.
* `cut_sideBySide`, `withStop_sideBySide`: for two permutations side by side, that is, for the products of the words of
  both, the words are cut on both sides, and the numbers of the words with stops are added.
* `cut_letter`, `withStop_letter`: the case in which the second factor is a word with one letter.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Equiv (Perm)
open scoped Classical

/-! ## Words without stops -/

/-- **The words without stops are the same** for permutations which are the same up to the stops. If the word of `x` has
no stop, the letters of this word are the same for both permutations. -/
theorem SameUpToStops.mk_iff {X : Type} {S : X → Prop} {π π' : Perm X}
    (h : SameUpToStops S π π') {x : X} (hx : ∀ y, (Quot.mk _ y : Quot fun x y => y = π x) = Quot.mk _ x → ¬S y)
    (y : X) : (Quot.mk _ y : Quot fun x y => y = π' x) = Quot.mk _ x ↔
      (Quot.mk _ y : Quot fun x y => y = π x) = Quot.mk _ x := by
  constructor
  · intro h1
    -- the letters in the word of `x` for `π` are a set which is mapped to itself by `π'`
    have h2 (y : X) : ((Quot.mk _ (π' y) : Quot fun x y => y = π x) = Quot.mk _ x) =
        ((Quot.mk _ y : Quot fun x y => y = π x) = Quot.mk _ x) := by
      refine propext ⟨fun h3 => ?_, fun h3 => ?_⟩
      · have h4 : π (π.symm (π' y)) = π' y := π.apply_symm_apply _
        have h5 : (Quot.mk _ (π.symm (π' y)) : Quot fun x y => y = π x) = Quot.mk _ x := by
          rw [← mk_next π, h4]
          exact h3
        have h6 : π' (π.symm (π' y)) = π' y := (h _ (by rw [h4]; exact hx _ h3)).trans h4
        rwa [π'.injective h6] at h5
      · have h4 : (Quot.mk _ (π y) : Quot fun x y => y = π x) = Quot.mk _ x := (mk_next π y).trans h3
        rw [h y (hx _ h4)]
        exact h4
    have h3 := congrArg (Quot.lift (fun y => (Quot.mk _ y : Quot fun x y => y = π x) = Quot.mk _ x)
      fun a b hab => by rw [hab, h2]) h1
    exact h3.mpr rfl
  · intro h1
    have h2 (y : X) : ((Quot.mk _ (π y) : Quot fun x y => y = π x) = Quot.mk _ x →
        (Quot.mk _ (π y) : Quot fun x y => y = π' x) = Quot.mk _ x) =
          ((Quot.mk _ y : Quot fun x y => y = π x) = Quot.mk _ x →
            (Quot.mk _ y : Quot fun x y => y = π' x) = Quot.mk _ x) := by
      rw [mk_next]
      refine propext (forall_congr' fun h3 => ?_)
      rw [← h y (hx _ ((mk_next π y).trans h3)), mk_next]
    have h3 := congrArg (Quot.lift (fun y => (Quot.mk _ y : Quot fun x y => y = π x) = Quot.mk _ x →
      (Quot.mk _ y : Quot fun x y => y = π' x) = Quot.mk _ x) fun a b hab => by rw [hab, h2]) h1
    exact h3.mpr (fun _ => rfl) h1

/-- All stops are in one word, also for other names of the letters. -/
theorem Joined.permCongr {X Y : Type} {S : X → Prop} {π : Perm X} (ρ : X ≃ Y) (h : Joined S π) :
    Joined (S ∘ ρ.symm) (ρ.permCongr π) := fun s s' hs hs' => by
  have h1 := (mk_permCongr ρ).mpr (h _ _ hs hs')
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1

/-- If all stops are in one word, there is at most one word with stops, and the exponent `b - 1` is zero. -/
theorem Joined.withStop_sub_one {k : ℕ} {S : Fin k → Prop} {π : Perm (Fin k)} (h : Joined S π) :
    withStop S π - 1 = 0 := Nat.sub_eq_zero_of_le h.withStop_le

/-! ## Words side by side -/

section Beside

variable {m k : ℕ}

/-- The word of a letter for two permutations side by side, as a word of the first or of the second permutation. -/
def besideWord (σ : Perm (Fin m)) (π : Perm (Fin k)) :
    Fin (m + k) → (Quot fun x y => y = σ x) ⊕ (Quot fun x y => y = π x) :=
  Fin.addCases (motive := fun _ => _) (fun s => .inl (Quot.mk _ s)) fun t => .inr (Quot.mk _ t)

section Words

variable (σ : Perm (Fin m)) (π : Perm (Fin k))

theorem besideWord_left (s : Fin m) : besideWord σ π (Fin.castAdd k s) = .inl (Quot.mk _ s) := by
  rw [besideWord, Fin.addCases_left]

theorem besideWord_right (t : Fin k) : besideWord σ π (Fin.natAdd m t) = .inr (Quot.mk _ t) := by
  rw [besideWord, Fin.addCases_right]

/-- **The words of two permutations side by side** are the words of the first and those of the second. -/
def besideWords : (Quot fun x y => y = sideBySide σ π x) ≃ (Quot fun x y => y = σ x) ⊕ (Quot fun x y => y = π x) where
  toFun := Quot.lift (besideWord σ π) fun x y h => by
    subst h
    induction x using Fin.addCases with
    | left s => rw [sideBySide_left, besideWord_left, besideWord_left, mk_next]
    | right t => rw [sideBySide_right, besideWord_right, besideWord_right, mk_next]
  invFun := Sum.elim (Quot.map (Fin.castAdd k) fun x y h => by rw [h, sideBySide_left])
    (Quot.map (Fin.natAdd m) fun x y h => by rw [h, sideBySide_right])
  left_inv z := by
    obtain ⟨x, rfl⟩ := Quot.exists_rep z
    change Sum.elim _ _ (besideWord σ π x) = _
    induction x using Fin.addCases with
    | left s => rw [besideWord_left]; rfl
    | right t => rw [besideWord_right]; rfl
  right_inv z := by
    rcases z with z | z <;> obtain ⟨x, rfl⟩ := Quot.exists_rep z
    · exact besideWord_left σ π x
    · exact besideWord_right σ π x

end Words

variable {S : Fin (m + k) → Prop} {σ σ' : Perm (Fin m)} {π π' : Perm (Fin k)}

theorem besideWords_left (s : Fin m) : besideWords σ π (Quot.mk _ (Fin.castAdd k s)) = .inl (Quot.mk _ s) :=
  besideWord_left σ π s

theorem besideWords_right (t : Fin k) : besideWords σ π (Quot.mk _ (Fin.natAdd m t)) = .inr (Quot.mk _ t) :=
  besideWord_right σ π t

theorem SameUpToStops.sideBySide (h : SameUpToStops (S ∘ Fin.castAdd k) σ σ')
    (h' : SameUpToStops (S ∘ Fin.natAdd m) π π') :
    SameUpToStops S (Strings.sideBySide σ π) (Strings.sideBySide σ' π') := fun x hx => by
  induction x using Fin.addCases with
  | left s =>
    rw [sideBySide_left] at hx
    rw [sideBySide_left, sideBySide_left, h s hx]
  | right t =>
    rw [sideBySide_right] at hx
    rw [sideBySide_right, sideBySide_right, h' t hx]

theorem OneStop.sideBySide (h : OneStop (S ∘ Fin.castAdd k) σ) (h' : OneStop (S ∘ Fin.natAdd m) π) :
    OneStop S (Strings.sideBySide σ π) := fun x y hx hy hxy => by
  have h1 := congrArg (besideWords σ π) hxy
  induction x using Fin.addCases with
  | left s =>
    induction y using Fin.addCases with
    | left s' =>
      rw [besideWords_left, besideWords_left] at h1
      rw [h s s' hx hy (Sum.inl_injective h1)]
    | right t' =>
      rw [besideWords_left, besideWords_right] at h1
      exact absurd h1 Sum.inl_ne_inr
  | right t =>
    induction y using Fin.addCases with
    | left s' =>
      rw [besideWords_left, besideWords_right] at h1
      exact absurd h1 Sum.inr_ne_inl
    | right t' =>
      rw [besideWords_right, besideWords_right] at h1
      rw [h' t t' hx hy (Sum.inr_injective h1)]

variable (S σ π)

/-- **Two permutations side by side** are cut on both sides. -/
theorem cut_sideBySide :
    cut S (sideBySide σ π) = sideBySide (cut (S ∘ Fin.castAdd k) σ) (cut (S ∘ Fin.natAdd m) π) :=
  (same_cut.sideBySide same_cut).cut_eq (oneStop_cut.sideBySide oneStop_cut)

/-- The numbers of the words with stops are added. -/
theorem withStop_sideBySide : withStop S (sideBySide σ π) =
    withStop (S ∘ Fin.castAdd k) σ + withStop (S ∘ Fin.natAdd m) π := by
  rw [withStop, withStop, withStop, ← Nat.card_sum]
  refine Nat.card_congr (((besideWords σ π).subtypeEquiv (q := Sum.elim
    (fun z => ¬∀ s, Quot.mk _ s = z → ¬(S ∘ Fin.castAdd k) s) fun z => ¬∀ t, Quot.mk _ t = z → ¬(S ∘ Fin.natAdd m) t)
      fun z => ?_).trans Equiv.subtypeSum)
  obtain ⟨x, rfl⟩ := Quot.exists_rep z
  have h (y : Fin (m + k)) : (Quot.mk _ y : Quot fun x y => y = sideBySide σ π x) = Quot.mk _ x ↔
      besideWords σ π (Quot.mk _ y) = besideWords σ π (Quot.mk _ x) := (besideWords σ π).injective.eq_iff.symm
  refine Iff.trans (not_congr (forall_congr' fun y => imp_congr_left (h y))) ?_
  induction x using Fin.addCases with
  | left s =>
    rw [besideWords_left]
    refine not_congr ⟨fun h1 s' hs => h1 _ ((besideWords_left s').trans (congrArg _ hs)), fun h1 y hy => ?_⟩
    induction y using Fin.addCases with
    | left s' => exact h1 s' (Sum.inl_injective ((besideWords_left s').symm.trans hy))
    | right t' => exact absurd ((besideWords_right t').symm.trans hy) Sum.inr_ne_inl
  | right t =>
    rw [besideWords_right]
    refine not_congr ⟨fun h1 t' ht => h1 _ ((besideWords_right t').trans (congrArg _ ht)), fun h1 y hy => ?_⟩
    induction y using Fin.addCases with
    | left s' => exact absurd ((besideWords_left s').symm.trans hy) Sum.inl_ne_inr
    | right t' => exact h1 t' (Sum.inr_injective ((besideWords_right t').symm.trans hy))

variable (S : Fin (m + 1) → Prop)

/-- One more word with one letter does not change when the words are cut. -/
theorem cut_letter : cut S (sideBySide σ (1 : Perm (Fin 1))) = sideBySide (cut (S ∘ Fin.castAdd 1) σ) 1 :=
  (cut_sideBySide S σ 1).trans (congrArg _ (Equiv.ext fun _ => Subsingleton.elim (α := Fin 1) _ _))

/-- One more word with one letter is a word with a stop, if the letter is a stop. -/
theorem withStop_letter : withStop S (sideBySide σ (1 : Perm (Fin 1))) =
    withStop (S ∘ Fin.castAdd 1) σ + if S (Fin.natAdd m 0) then 1 else 0 := by
  have h : OneStop (S ∘ Fin.natAdd m) (1 : Perm (Fin 1)) := fun s s' _ _ _ => Subsingleton.elim (α := Fin 1) s s'
  rw [withStop_sideBySide, h.withStop_eq, stops]
  refine congrArg (_ + ·) ?_
  split_ifs with h1
  · exact Fintype.card_eq_one_iff.mpr ⟨⟨0, h1⟩, fun s => Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun s => h1 (by
      have h2 := s.2
      rwa [Subsingleton.elim (α := Fin 1) s.1 0] at h2)⟩

end Beside

end HTProof.Strings
end
