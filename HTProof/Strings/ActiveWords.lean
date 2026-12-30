module

public import HTProof.Strings.SurfaceGenus

/-!
# Words with letters in pairs

Layer A of `SPEC.md`, for section 8: no graph and no field appears here. As in `SurfaceGenus.lean` the words are the
cycles of a permutation `σ` of the letters, some of the letters are joined in pairs, and the words are divided into
groups. The two letters of a pair are in different groups.

`card_active_le`: let the groups other than `v` be connected by the pairs without a letter in `v`. Then at most
`genus + 1` words of the group `v` have letters in pairs.

The proof is Euler's relation for finer groups. Let `n` be the number of the groups, and let `k` words of `v` have
letters in pairs. Each of these words becomes a group, and the other words of `v` are added to another group. The
resulting `n - 1 + k` groups are connected, so `2 (n - 1 + k) + boundary components ≤ words + pairs + 2` by `euler`. The
right-hand side is `2 n + 2 genus + boundary components` by the definition of the genus (`count_eq`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings.Surface

open Equiv (Perm)
open Function
open scoped Classical

variable {V K B : Type} {l : ℕ} [Fintype V] [Finite K] [Finite B] (e : Fin l ≃ V ⊕ V ⊕ K) (σ : Perm (Fin l))

/-- **At most `genus + 1` words of a group have letters in pairs.** The words are divided into groups by a function `g`
which is constant on the words. By `hp` the two letters of a pair are in different groups. The hypothesis `hv` says that
the groups other than `v` are connected by the pairs without a letter in `v`: a function on the groups with equal values
for the two letters of each of these pairs is constant on the groups other than `v`. -/
theorem card_active_le (g : Fin l → B) (hg : ∀ x, g (σ x) = g x)
    (hp : ∀ x, partner e x ≠ x → g (partner e x) ≠ g x) (v : B)
    (hv : ∀ f : B → Prop, (∀ x, g x ≠ v → g (partner e x) ≠ v → f (g x) = f (g (partner e x))) →
      ∀ b b', b ≠ v → b' ≠ v → f b = f b') :
    Nat.card {z : Quot fun x y => y = σ x // ∃ x, Quot.mk _ x = z ∧ g x = v ∧ partner e x ≠ x} ≤
      genus e σ (Nat.card B) + 1 := by
  let R : Fin l → Fin l → Prop := fun x y => y = σ x
  let Act : Quot R → Prop := fun z => ∃ x, Quot.mk R x = z ∧ g x = v ∧ partner e x ≠ x
  change Nat.card {z // Act z} ≤ _
  rcases isEmpty_or_nonempty {z // Act z} with h | ⟨⟨_, x₀, -, hx₀, hx₀'⟩⟩
  · rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  -- another group, which a pair joins to `v`
  let u₀ := g (partner e x₀)
  have hu₀ : u₀ ≠ v := fun h => hp x₀ hx₀' (h.trans hx₀.symm)
  -- the groups are connected, and each of them has a word
  have h1 (b : B) : (Quot.mk _ b : Quot (Joined e g)) = Quot.mk _ u₀ := by
    by_cases hb : b = v
    · exact Quot.sound ⟨x₀, hb.trans hx₀.symm, rfl⟩
    · refine (hv (fun b => (Quot.mk _ b : Quot (Joined e g)) = Quot.mk _ u₀) (fun x _ _ => ?_) b u₀ hb hu₀).mpr rfl
      rw [show (Quot.mk _ (g x) : Quot (Joined e g)) = Quot.mk _ (g (partner e x)) from Quot.sound ⟨x, rfl, rfl⟩]
  have hc : Nat.card (Quot (Joined e g)) = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b => by
      obtain ⟨a, rfl⟩ := Quot.exists_rep a
      obtain ⟨b, rfl⟩ := Quot.exists_rep b
      rw [h1 a, h1 b]⟩, ⟨Quot.mk _ v⟩⟩
  have hs : Surjective g := fun b => by
    by_contra! hb
    have h2 := congrArg (Quot.lift (· = b) (by
      rintro _ _ ⟨x, rfl, rfl⟩
      simp only [hb])) (h1 b)
    exact hb (partner e x₀) (h2.mp rfl)
  -- the finer groups
  let g' : Fin l → {b // b ≠ v} ⊕ {z // Act z} := fun x =>
    if h : g x ≠ v then .inl ⟨g x, h⟩ else if h' : Act (Quot.mk R x) then .inr ⟨_, h'⟩ else .inl ⟨u₀, hu₀⟩
  have h2 {x} (h : g x ≠ v) : g' x = .inl ⟨g x, h⟩ := dite_eq_left h
  have h3 {x} (h : g x = v) (h' : partner e x ≠ x) : g' x = .inr ⟨Quot.mk R x, x, rfl, h, h'⟩ :=
    (dite_eq_right (not_not.mpr h)).trans (dite_eq_left ⟨x, rfl, h, h'⟩)
  have hg' (x) : g' (σ x) = g' x := by
    simp only [g', hg, show Quot.mk R (σ x) = Quot.mk R x from (Quot.sound (show R x (σ x) from rfl)).symm]
  have hs' : Surjective g' := by
    rintro (⟨b, hb⟩ | ⟨z, x, rfl, h, h'⟩)
    · obtain ⟨x, rfl⟩ := hs b
      exact ⟨x, h2 hb⟩
    · exact ⟨x, h3 h h'⟩
  -- they are connected
  have h4 (x) : (Quot.mk _ (g' x) : Quot (Joined e g')) = Quot.mk _ (g' (partner e x)) := Quot.sound ⟨x, rfl, rfl⟩
  have h5 (b : {b // b ≠ v}) : (Quot.mk _ (.inl b) : Quot (Joined e g')) = Quot.mk _ (.inl ⟨u₀, hu₀⟩) := by
    refine ((hv (fun b => ∃ hb : b ≠ v, (Quot.mk _ (.inl ⟨b, hb⟩) : Quot (Joined e g')) = Quot.mk _ (.inl ⟨u₀, hu₀⟩))
      (fun x hx hx' => ?_) b.1 u₀ b.2 hu₀).mpr ⟨hu₀, rfl⟩).2
    have h := h4 x
    rw [h2 hx, h2 hx'] at h
    exact propext ⟨fun ⟨_, h'⟩ => ⟨hx', h.symm.trans h'⟩, fun ⟨_, h'⟩ => ⟨hx, h.trans h'⟩⟩
  have h6 (q : Quot (Joined e g')) : q = Quot.mk _ (.inl ⟨u₀, hu₀⟩) := by
    obtain ⟨b | ⟨z, x, rfl, h, h'⟩, rfl⟩ := Quot.exists_rep q
    · exact h5 b
    · rw [← h3 h h', h4 x, h2 fun h'' => hp x h' (h''.trans h.symm)]
      exact h5 _
  have hc' : Nat.card (Quot (Joined e g')) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (h6 a).trans (h6 b).symm⟩, ⟨Quot.mk _ (.inl ⟨u₀, hu₀⟩)⟩⟩
  -- the numbers of the groups
  have h7 := euler e σ g' hg' hs'
  rw [hc', ← cycleCount_card, ← cycleCount_card, Nat.card_sum] at h7
  have h8 : Nat.card {b // b ≠ v} + 1 = Nat.card B :=
    Finite.card_option.symm.trans (Nat.card_congr (Equiv.optionSubtypeNe v))
  have h9 := count_eq e σ g hg hs hc
  omega

end HTProof.Strings.Surface
end
