module

public import HTProof.Strings.Juxtaposition
public import HTProof.Strings.SurfaceGenus

/-!
# Maps of the letters and surfaces

Layer A of `SPEC.md`, for section 8: no graph and no field appears here. As in `IndexLines.lean` let `φ` be a
permutation of the letters `X`, and let some of them remain. Let the same be given for the letters `X'`, and let
`e : X' → X` be an injective map which commutes with the permutations and respects the remaining letters, such that all
letters which are not in its image remain (`Lines.Embeds`). Then `e` gives a bijection of the closed lines
(`Lines.Embeds.closedEquiv`), and the next remaining letters correspond to each other (`Lines.Embeds.next_map`).

For the surfaces of `SurfaceGenus.lean` this is the case if letters without a partner are added, or if the letters are
written in another order (`Surface.embeds_boundary`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Equiv (Perm)
open Function
open scoped Classical

/-! ## Index lines -/

namespace Lines

variable {X X' K K' : Type}

/-- **An injective map of the letters** `e` which commutes with the permutations. A letter `x` remains if and only if
`e x` remains, and all letters which are not in the image of `e` remain. -/
structure Embeds (φ : Perm X) (f : K → X) (φ' : Perm X') (f' : K' → X') (e : X' → X) : Prop where
  injective : Injective e
  step : ∀ x, φ (e x) = e (φ' x)
  rest : ∀ x, e x ∈ Set.range f ↔ x ∈ Set.range f'
  new : ∀ x, x ∉ Set.range e → x ∈ Set.range f

namespace Embeds

variable {φ : Perm X} {f : K → X} {φ' : Perm X'} {f' : K' → X'} {e : X' → X} (h : Embeds φ f φ' f' e)
  (hf : Injective f) (hf' : Injective f')
include h

theorem iterate (n : ℕ) (x : X') : φ^[n] (e x) = e (φ'^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, iterate_succ_apply, h.step, ih]

/-- A function on the letters is constant along the lines if this is true for the letters in the image of `e`. -/
theorem constant {Y : Type*} {a : X → Y} (ha : Constant φ' f' (a ∘ e)) : Constant φ f a := by
  intro x hx
  obtain ⟨x, rfl⟩ := not_not.mp (mt (h.new x) hx)
  rw [h.step]
  exact ha x (mt (h.rest x).mpr hx)

/-- The line through the image of a letter. -/
def lineMap : Line φ' f' → Line φ f :=
  Quot.map e fun x y hxy => ⟨mt (h.rest x).mp hxy.1, by rw [hxy.2, h.step]⟩

theorem last_lineMap (l : Line φ' f') : last φ hf (h.lineMap l) = none ↔ last φ' hf' l = none := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep l
  change first φ f (e x) = none ↔ first φ' f' x = none
  rw [first_eq_none, first_eq_none]
  constructor
  · intro h1 n k hk
    obtain ⟨k', hk'⟩ := (h.rest _).mpr ⟨k, hk⟩
    exact h1 n k' (hk'.trans (h.iterate n x).symm)
  · intro h1 n k hk
    rw [h.iterate] at hk
    obtain ⟨k', hk'⟩ := (h.rest _).mp ⟨k, hk⟩
    exact h1 n k' hk'

/-- **The closed lines correspond to each other.** -/
def closedEquiv : Closed φ' hf' ≃ Closed φ hf :=
  Equiv.ofBijective (fun l => ⟨h.lineMap l.1, (h.last_lineMap hf hf' l.1).mpr l.2⟩) (by
    constructor
    · -- letters with images on the same line are on the same line
      let R (x : X) : Option (Line φ' f') := if hx : ∃ x', e x' = x then some (Quot.mk _ hx.choose) else none
      have h1 (x : X') : R (e x) = some (Quot.mk _ x) := by
        have hx : ∃ x', e x' = e x := ⟨x, rfl⟩
        exact (dite_eq_left hx).trans (congrArg (fun y => some (Quot.mk _ y)) (h.injective hx.choose_spec))
      have h2 (x y : X) (hxy : Step φ f x y) : R x = R y := by
        obtain ⟨x, rfl⟩ := not_not.mp (mt (h.new x) hxy.1)
        rw [hxy.2, h.step, h1, h1]
        exact congrArg some (Quot.sound ⟨mt (h.rest x).mpr hxy.1, rfl⟩)
      rintro ⟨l, hl⟩ ⟨l', hl'⟩ h3
      obtain ⟨x, rfl⟩ := Quot.exists_rep l
      obtain ⟨y, rfl⟩ := Quot.exists_rep l'
      have h4 := congrArg (Quot.lift R h2) (congrArg Subtype.val h3)
      change R (e x) = R (e y) at h4
      rw [h1, h1] at h4
      exact Subtype.ext (Option.some_injective _ h4)
    · rintro ⟨l, hl⟩
      obtain ⟨x, rfl⟩ := Quot.exists_rep l
      obtain ⟨x, rfl⟩ : x ∈ Set.range e := by
        by_contra hx
        obtain ⟨k, rfl⟩ := h.new x hx
        exact Option.some_ne_none _ ((first_apply φ hf k).symm.trans hl)
      exact ⟨⟨Quot.mk _ x, (h.last_lineMap hf hf' (Quot.mk _ x)).mp hl⟩, rfl⟩)

/-- A function which is constant along the lines has the same values on corresponding closed lines. -/
theorem closedEquiv_out {Y : Type*} {a : X → Y} (ha : Constant φ' f' (a ∘ e)) (l : Closed φ' hf') :
    a (h.closedEquiv hf hf' l).1.out = a (e l.1.out) := by
  have h1 : (Quot.mk _ (h.closedEquiv hf hf' l).1.out : Line φ f) = Quot.mk _ (e l.1.out) := by
    rw [Quot.out_eq]
    exact congrArg h.lineMap (Quot.out_eq l.1).symm
  exact congrArg (Quot.lift a fun x y hxy => by rw [hxy.2, h.constant ha x hxy.1]) h1

variable [Finite X] [Finite K] [Finite X'] [Finite K']

/-- **The next remaining letters correspond to each other.** -/
theorem next_map {k' : K'} {k l : K} (h1 : f k = e (f' k')) (h2 : f l = e (f' (next φ' hf' k'))) :
    next φ hf k = l := by
  refine Option.some_injective _ ((first_next' φ hf k).symm.trans ?_)
  obtain ⟨n, h3, h4⟩ := (first_eq_some φ' hf').mp (first_next' φ' hf' k')
  refine (first_eq_some φ hf).mpr ⟨n, ?_, fun m hm => ?_⟩
  · rw [h1, h.step, h.iterate, h2, h3]
  · rw [h1, h.step, h.iterate]
    exact mt (h.rest _).mp (h4 m hm)

end Embeds

/-- If the next letter remains, it is the next remaining letter. -/
theorem next_eq {φ : Perm X} {f : K → X} (hf : Injective f) [Finite X] [Finite K] {k l : K} (h : φ (f k) = f l) :
    next φ hf k = l := by
  refine Option.some_injective _ ((first_next' φ hf k).symm.trans ?_)
  rw [h, first_apply φ hf]

end Lines

/-! ## The number of the cycles -/

section Count

variable {l m k : ℕ}

/-- The number of the cycles of two permutations side by side. -/
theorem cycleCount_sideBySide (σ : Perm (Fin m)) (π : Perm (Fin k)) :
    cycleCount (sideBySide σ π) = cycleCount σ + cycleCount π := by
  refine Nat.pow_right_injective le_rfl ?_
  change 2 ^ _ = 2 ^ _
  rw [pow_add, ← Lines.card_fixed, ← Lines.card_fixed, ← Lines.card_fixed, ← Fintype.card_prod]
  refine Fintype.card_congr (((Fin.appendEquiv m k).symm.subtypeEquiv
    (q := fun p : (Fin m → Fin 2) × (Fin k → Fin 2) => (∀ s, p.1 (σ s) = p.1 s) ∧ ∀ s, p.2 (π s) = p.2 s)
      fun p => ⟨fun h => ⟨fun s => ?_, fun s => ?_⟩, fun h s => ?_⟩).trans
        (Equiv.subtypeProdEquivProd (p := fun a : Fin m → Fin 2 => ∀ s, a (σ s) = a s)
          (q := fun a : Fin k → Fin 2 => ∀ s, a (π s) = a s)))
  · have h1 := h (Fin.castAdd k s)
    rwa [sideBySide_left] at h1
  · have h1 := h (Fin.natAdd m s)
    rwa [sideBySide_right] at h1
  · induction s using Fin.addCases with
    | left s => rw [sideBySide_left]; exact h.1 s
    | right s => rw [sideBySide_right]; exact h.2 s

/-- The cycles of a permutation which respects two complementary sets of letters. -/
theorem cycleCount_split {e : Fin m → Fin l} {r : Fin k → Fin l} (h : Bijective (Fin.append e r)) {τ : Perm (Fin l)}
    {σ : Perm (Fin m)} {π : Perm (Fin k)} (h1 : ∀ s, τ (e s) = e (σ s)) (h2 : ∀ s, τ (r s) = r (π s)) :
    cycleCount τ = cycleCount σ + cycleCount π := by
  rw [← cycleCount_sideBySide, ← cycleCount_conj (Equiv.ofBijective _ h)]
  refine congrArg cycleCount (Equiv.ext fun s => ?_)
  obtain ⟨s, rfl⟩ := (Equiv.ofBijective _ h).surjective s
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply, Equiv.ofBijective_apply]
  induction s using Fin.addCases with
  | left s => rw [sideBySide_left, Fin.append_left, Fin.append_left, h1]
  | right s => rw [sideBySide_right, Fin.append_right, Fin.append_right, h2]

end Count

/-! ## Surfaces -/

namespace Surface

variable {X X' V V' K K' : Type} {E : X ≃ V ⊕ V ⊕ K} {E' : X' ≃ V' ⊕ V' ⊕ K'} {σ : Perm X} {σ' : Perm X'} {e : X' → X}

/-- The letters which remain are those without a partner. -/
theorem partner_eq_iff (x : X) : partner E x = x ↔ x ∈ Set.range (rest E) := by
  refine letter_cases E (P := fun x => partner E x = x ↔ x ∈ Set.range (rest E)) (fun v => ?_) (fun v => ?_)
    (fun k => ⟨fun _ => ⟨k, rfl⟩, fun _ => partner_rest E k⟩) x
  · refine iff_of_false (fun h => ?_) (start_notMem E v)
    rw [partner_start] at h
    exact Sum.inr_ne_inl (E.symm.injective h)
  · refine iff_of_false (fun h => ?_) (finish_notMem E v)
    rw [partner_finish] at h
    exact Sum.inl_ne_inr (E.symm.injective h)

/-- **Maps of the letters which respect the words and the pairs.** The letters which are not in the image have no
partner. -/
theorem embeds_boundary (he : Injective e) (hσ : ∀ x, σ (e x) = e (σ' x))
    (hp : ∀ x, partner E (e x) = e (partner E' x)) (hn : ∀ x, x ∉ Set.range e → partner E x = x) :
    Lines.Embeds (boundary E σ) (rest E) (boundary E' σ') (rest E') e where
  injective := he
  step x := by rw [boundary_apply, boundary_apply, hp, hσ]
  rest x := by rw [← partner_eq_iff, ← partner_eq_iff, hp, he.eq_iff]
  new x hx := (partner_eq_iff x).mp (hn x hx)

/-- The genus is the same if as many cycles are added to the words as to the boundary. -/
theorem genus_congr {l l' : ℕ} [Fintype V] [Finite K] [Fintype V'] [Finite K'] {E : Fin l ≃ V ⊕ V ⊕ K}
    {E' : Fin l' ≃ V' ⊕ V' ⊕ K'} {σ : Perm (Fin l)} {σ' : Perm (Fin l')} (n d : ℕ)
    (hV : Fintype.card V = Fintype.card V') (h1 : cycleCount σ = cycleCount σ' + d)
    (h2 : cycleCount (boundary E σ) = cycleCount (boundary E' σ') + d) : genus E σ n = genus E' σ' n := by
  rw [genus, genus, h1, h2, hV, Nat.add_right_comm, Nat.add_sub_add_right]

end Surface

end HTProof.Strings
end
