module

public import HTProof.Strings.SurfaceGenus

/-!
# Letters which are words of their own

Layer A of `SPEC.md`, for section 8: no graph and no field appears here. As in `SurfaceGenus.lean` let `σ` map every
letter to the next one of its word, and let some of the letters be joined in pairs. Let `S` be a set of letters which
contains with every letter its partner, and let every letter of `S` be a word of one letter, `σ x = x`. An example are
the letters of the fields without indices.

* `Surface.next_fixed`: a letter of `S` which remains is again a word of one letter.
* `Surface.exists_fixedLines`: every pair of letters of `S` gives one closed index line, which goes through the two
  letters of the pair, and these are all closed lines through letters of `S`.
* `Surface.card_fixedLetters`: the number of the letters of `S` is twice the number of these lines plus the number of
  the letters of `S` which remain.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings.Surface

open Equiv (Perm)
open Function
open scoped Classical

variable {X V K : Type} (e : X ≃ V ⊕ V ⊕ K) (σ : Perm X) (S : X → Prop)

section

variable {S} (hσ : ∀ x, S x → σ x = x)
include hσ

/-- A letter of `S` which remains is again a word of one letter. -/
theorem next_fixed [Finite X] [Finite K] {k : K} (h : S (rest e k)) :
    Lines.next (boundary e σ) (rest_injective e) k = k := by
  have h1 := Lines.first_next' (boundary e σ) (rest_injective e) k
  rw [boundary_rest, hσ _ h, Lines.first_apply _ (rest_injective e)] at h1
  exact (Option.some.inj h1).symm

/-- The next letter is in `S` only if the letter is. -/
theorem fixed_iff (x : X) : S (σ x) ↔ S x := by
  constructor
  · intro h
    have h1 := σ.injective (hσ _ h)
    rwa [h1] at h
  · intro h
    rwa [hσ x h]

variable (hS : ∀ x, S (partner e x) ↔ S x)
include hS

/-- Along an index line all letters are in `S` or none is. -/
theorem fixed_step (x : X) : S (boundary e σ x) ↔ S x := by
  rw [boundary_apply, fixed_iff σ hσ, hS]

theorem fixed_line {x y : X} (h : (Quot.mk _ x : Lines.Line (boundary e σ) (rest e)) = Quot.mk _ y) : S x ↔ S y := by
  have h1 := congrArg (Quot.lift S fun x y h => propext (by rw [h.2, fixed_step e σ hσ hS])) h
  exact iff_of_eq h1

/-- The pair of a letter of `S`. -/
def pairOf (S : X → Prop) (x : X) : Option V :=
  if S x then Sum.elim some (Sum.elim some fun _ => none) (e x) else none

theorem pairOf_step (x : X) : pairOf e S (boundary e σ x) = pairOf e S x := by
  by_cases h : S x
  · have h1 : boundary e σ x = partner e x := hσ _ ((hS x).mpr h)
    rw [h1, pairOf, pairOf, ite_eq_left h, ite_eq_left ((hS x).mpr h)]
    refine letter_cases e (P := fun x => Sum.elim some (Sum.elim some fun _ => none) (e (partner e x)) =
      Sum.elim some (Sum.elim some fun _ => none) (e x)) (fun v => ?_) (fun v => ?_) (fun k => ?_) x
    · rw [partner_start]; simp [start, finish]
    · rw [partner_finish]; simp [start, finish]
    · rw [partner_rest]
  · rw [pairOf, pairOf, ite_eq_right h, ite_eq_right fun h1 => h ((fixed_step e σ hσ hS x).mp h1)]

theorem pairOf_line {x y : X} (h : (Quot.mk _ x : Lines.Line (boundary e σ) (rest e)) = Quot.mk _ y) :
    pairOf e S x = pairOf e S y :=
  congrArg (Quot.lift (pairOf e S) fun x y h => by rw [h.2, pairOf_step e σ hσ hS]) h

/-- **The closed lines through letters of `S`** are in bijection with the pairs of letters of `S`. -/
theorem exists_fixedLines : ∃ E : {v // S (start e v)} ≃
    {c : Lines.Closed (boundary e σ) (rest_injective e) // S c.1.out},
      ∀ v, (Quot.mk _ (start e v.1) : Lines.Line (boundary e σ) (rest e)) = (E v).1.1 := by
  have h0 {v : V} (h : S (start e v)) : pairOf e S (start e v) = some v := by
    rw [pairOf, ite_eq_left h]
    simp [start]
  have h1 {v : V} (h : S (start e v)) :
      Lines.last (boundary e σ) (rest_injective e) (Quot.mk _ (start e v)) = none := by
    by_contra h2
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp h2
    have h3 := pairOf_line e σ hσ hS (Lines.mk_of_last _ (rest_injective e) hk)
    rw [h0 h, pairOf] at h3
    split_ifs at h3
    simp [rest] at h3
  let E (v : {v // S (start e v)}) : {c : Lines.Closed (boundary e σ) (rest_injective e) // S c.1.out} :=
    ⟨⟨Quot.mk _ (start e v.1), h1 v.2⟩, (fixed_line e σ hσ hS (Quot.out_eq _)).mpr v.2⟩
  refine ⟨Equiv.ofBijective E ⟨fun v v' h => ?_, fun c => ?_⟩, fun v => rfl⟩
  · have h2 := pairOf_line e σ hσ hS (congrArg (fun c => c.1.1) h)
    rw [h0 v.2, h0 v'.2] at h2
    exact Subtype.ext (Option.some.inj h2)
  · obtain ⟨c, hc⟩ := c
    obtain ⟨x, hx⟩ : ∃ x, c.1.out = x := ⟨_, rfl⟩
    have hx' : (Quot.mk _ x : Lines.Line (boundary e σ) (rest e)) = c.1 := by rw [← hx]; exact Quot.out_eq _
    rw [hx] at hc
    revert hc hx'
    refine letter_cases e (P := fun x => S x → Quot.mk _ x = c.1 → ∃ v, E v = ⟨c, _⟩) (fun v h h2 => ?_)
      (fun v h h2 => ?_) (fun k h h2 => ?_) x
    · exact ⟨⟨v, h⟩, Subtype.ext (Subtype.ext h2)⟩
    · have h3 : S (start e v) := by rwa [← partner_finish, hS]
      refine ⟨⟨v, h3⟩, Subtype.ext (Subtype.ext (Eq.trans ?_ h2))⟩
      refine (Quot.sound ⟨finish_notMem e v, ?_⟩).symm
      rw [boundary_apply, partner_finish, hσ _ h3]
    · have h3 := c.2
      rw [← h2, Lines.last_mk, Lines.first_apply _ (rest_injective e)] at h3
      exact absurd h3 (Option.some_ne_none _)

/-- The number of the closed lines through letters of `S` is the number of the pairs of letters of `S`. -/
theorem card_fixedLines [Fintype X] [Fintype V] :
    Fintype.card {c : Lines.Closed (boundary e σ) (rest_injective e) // S c.1.out} =
      Fintype.card {v // S (start e v)} := by
  obtain ⟨E, -⟩ := exists_fixedLines e σ hσ hS
  exact (Fintype.card_congr E).symm

end

/-- **The letters of `S`** are the two letters of every pair in `S` and those which remain. -/
theorem card_fixedLetters [Fintype X] [Fintype V] [Fintype K] (hS : ∀ x, S (partner e x) ↔ S x) :
    Fintype.card {x // S x} = 2 * Fintype.card {v // S (start e v)} + Fintype.card {k // S (rest e k)} := by
  have h1 : Fintype.card {v // S (finish e v)} = Fintype.card {v // S (start e v)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun v => by rw [← partner_start, hS])
  have h2 : {x // S x} ≃ {v // S (start e v)} ⊕ {v // S (finish e v)} ⊕ {k // S (rest e k)} :=
    (e.subtypeEquiv (q := fun s => S (e.symm s)) fun x => by rw [Equiv.symm_apply_apply]).trans
      (Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) Equiv.subtypeSum))
  rw [Fintype.card_congr h2, Fintype.card_sum, Fintype.card_sum, h1]
  omega

end HTProof.Strings.Surface
end
