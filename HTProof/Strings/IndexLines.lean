module

public import HTProof.Strings.CycleProducts

/-!
# Index lines

Layer A of `SPEC.md`, for section 8: no graph and no field appears here. Let `φ` be a permutation of a finite set
`X`, the letters, and let `f : K → X` be an injective map whose image are the letters which remain. An index line goes
from `x` to `φ x`, unless `x` remains, where it ends. So the index lines are the classes of `x ∼ φ x` for the letters
`x` which do not remain (`Line`). A line which ends contains exactly one remaining letter, its last point
(`first`). The other lines are closed (`Closed`).

* `next φ hf` is the permutation of `K` which maps `k` to the end of the line through `φ (f k)`.
* `sum_lines`: the sum over all functions `a` on `X`, with values in a set `I` of indices of several types, which are
  constant along the lines. A closed line gives a factor, the number of the indices of its type, and what is left is
  the sum over the functions on `K`. By `apply_next` the index at `φ (f k)` is the one at `f (next k)`.
* `cycleCount_eq`: the cycles of `φ` are those of `next φ hf` and the closed lines.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Equiv (Perm)
open Function
open scoped Classical

namespace Lines

variable {X K : Type} (φ : Perm X) (f : K → X)

/-- One step along an index line, from a letter which does not remain. -/
def Step (x y : X) : Prop := x ∉ Set.range f ∧ y = φ x

/-- The index lines. -/
abbrev Line := Quot (Step φ f)

/-- A function on the letters is constant along the index lines. -/
def Constant {Y : Type*} (a : X → Y) : Prop := ∀ x, x ∉ Set.range f → a (φ x) = a x

/-- The first of the letters `x, φ x, φ² x, …` which remains, if there is one. -/
def first (x : X) : Option K :=
  if h : ∃ n k, f k = φ^[n] x then some (Nat.find_spec h).choose else none

variable {f} (hf : Injective f)

theorem first_eq_none {x : X} : first φ f x = none ↔ ∀ n k, f k ≠ φ^[n] x := by
  unfold first
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    exact h
  · push Not at h
    simpa using h

include hf in
/-- The first letter which remains, by the number of steps to it. -/
theorem first_eq_some {x : X} {k : K} :
    first φ f x = some k ↔ ∃ n, f k = φ^[n] x ∧ ∀ m < n, φ^[m] x ∉ Set.range f := by
  unfold first
  split_ifs with h
  · have h1 := (Nat.find_spec h).choose_spec
    have h2 (m : ℕ) (hm : m < Nat.find h) : φ^[m] x ∉ Set.range f := Nat.find_min h hm
    rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h1, h2⟩
    · rintro ⟨n, h3, h4⟩
      have h5 : Nat.find h = n := by
        refine le_antisymm (Nat.find_min' h ⟨k, h3⟩) (not_lt.mp fun h6 => h4 _ h6 ⟨_, h1⟩)
      refine hf (h1.trans ?_)
      rw [h5, h3]
  · simp only [false_iff]
    rintro ⟨n, h1, -⟩
    exact h ⟨n, k, h1⟩

include hf in
theorem first_apply (k : K) : first φ f (f k) = some k :=
  (first_eq_some φ hf).mpr ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

include hf in
theorem first_step {x : X} (hx : x ∉ Set.range f) : first φ f (φ x) = first φ f x := by
  refine Option.ext fun k => ?_
  rw [first_eq_some φ hf, first_eq_some φ hf]
  constructor
  · rintro ⟨n, h1, h2⟩
    refine ⟨n + 1, h1, fun m hm => ?_⟩
    cases m with
    | zero => exact hx
    | succ m => exact h2 m (by omega)
  · rintro ⟨n, h1, h2⟩
    cases n with
    | zero => exact absurd ⟨k, h1⟩ hx
    | succ n => exact ⟨n, h1, fun m hm => h2 (m + 1) (by omega)⟩

/-- The end of a line. -/
def last : Line φ f → Option K :=
  Quot.lift (first φ f) fun x y h => by rw [h.2, first_step φ hf h.1]

theorem last_mk (x : X) : last φ hf (Quot.mk _ x) = first φ f x := rfl

variable (f) in
/-- All letters up to the first one which remains are on the same line. -/
theorem mk_iterate (x : X) (n : ℕ) (h : ∀ m < n, φ^[m] x ∉ Set.range f) :
    (Quot.mk _ (φ^[n] x) : Line φ f) = Quot.mk _ x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ← ih fun m hm => h m (by omega)]
    exact (Quot.sound ⟨h n (Nat.lt_succ_self n), rfl⟩).symm

theorem mk_of_last {l : Line φ f} {k : K} (h : last φ hf l = some k) : Quot.mk _ (f k) = l := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep l
  obtain ⟨n, h1, h2⟩ := (first_eq_some φ hf).mp h
  rw [h1, mk_iterate φ f x n h2]

/-- The closed lines: no letter on them remains. -/
abbrev Closed := {l : Line φ f // last φ hf l = none}

/-- A line ends at a remaining letter, or it is closed. -/
def lineEquiv : Line φ f ≃ K ⊕ Closed φ hf where
  toFun l := if h : last φ hf l = none then .inr ⟨l, h⟩ else
    .inl ((last φ hf l).get (Option.isSome_iff_ne_none.mpr h))
  invFun := Sum.elim (fun k => Quot.mk _ (f k)) Subtype.val
  left_inv l := by
    dsimp only
    split_ifs with h
    · rfl
    · exact mk_of_last φ hf (Option.some_get _).symm
  right_inv s := by
    rcases s with k | ⟨l, h⟩
    · have h : last φ hf (Quot.mk _ (f k)) = some k := first_apply φ hf k
      simp [h]
    · simp [h]

theorem lineEquiv_remaining (k : K) : lineEquiv φ hf (Quot.mk _ (f k)) = .inl k :=
  (lineEquiv φ hf).apply_symm_apply (.inl k)

theorem lineEquiv_closed (l : Closed φ hf) : lineEquiv φ hf l.1 = .inr l :=
  (lineEquiv φ hf).apply_symm_apply (.inr l)

section Next

variable [Finite X]

theorem first_ne_none (k : K) : first φ f (φ (f k)) ≠ none := by
  intro h
  have h1 := orderOf_pos φ
  refine (first_eq_none φ).mp h (orderOf φ - 1) k ?_
  rw [← iterate_succ_apply, show (orderOf φ - 1).succ = orderOf φ by omega, Perm.iterate_eq_pow,
    pow_orderOf_eq_one, Perm.one_apply]

/-- The end of the line which begins after the letter `k`. -/
def nextFun (k : K) : K := (first φ f (φ (f k))).get (Option.isSome_iff_ne_none.mpr (first_ne_none φ k))

theorem first_next (k : K) : first φ f (φ (f k)) = some (nextFun (f := f) φ k) := (Option.some_get _).symm

theorem nextFun_injective (hf : Injective f) : Injective (nextFun φ (f := f)) := by
  have key {k k' : K} {n n' : ℕ} (hn : n ≤ n') (h : φ^[n] (φ (f k)) = φ^[n'] (φ (f k')))
      (h' : ∀ m < n', φ^[m] (φ (f k')) ∉ Set.range f) : k = k' := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 : f k = φ^[d] (f k') := by
      refine φ.injective (φ.injective.iterate n ?_)
      rw [h, iterate_add_apply, ← iterate_succ_apply, ← iterate_succ_apply' (f := φ)]
    cases d with
    | zero => exact hf h1
    | succ d => exact absurd ⟨k, h1⟩ (h' d (by omega))
  intro k k' h
  obtain ⟨n, h1, h2⟩ := (first_eq_some φ hf).mp (first_next φ k)
  obtain ⟨n', h3, h4⟩ := (first_eq_some φ hf).mp (first_next φ k')
  have h5 : φ^[n] (φ (f k)) = φ^[n'] (φ (f k')) := by rw [← h1, ← h3, h]
  rcases le_total n n' with hn | hn
  · exact key hn h5 h4
  · exact (key hn h5.symm h2).symm

variable [Finite K]

/-- **The permutation of the remaining letters**: from `k` go to `φ (f k)` and follow the index line to its end. -/
def next : Perm K := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (nextFun_injective φ hf))

theorem first_next' (k : K) : first φ f (φ (f k)) = some (next φ hf k) := first_next φ k

/-- The letter after `f k` is on the line which ends at `f (next k)`. -/
theorem mk_next (k : K) : (Quot.mk _ (φ (f k)) : Line φ f) = Quot.mk _ (f (next φ hf k)) :=
  (mk_of_last φ hf (l := Quot.mk _ (φ (f k))) (first_next' φ hf k)).symm

/-- A function which is constant along the lines has the same value at `φ (f k)` and at `f (next k)`. -/
theorem apply_next {Y : Type*} {a : X → Y} (ha : Constant φ f a) (k : K) :
    a (φ (f k)) = a (f (next φ hf k)) :=
  congrArg (Quot.lift a fun x y h => by rw [h.2, ha x h.1]) (mk_next φ hf k)

end Next

/-! ## Sums over indices -/

section Typed

variable {Y I A : Type*} (τ : I → A) (c : Y → A)

/-- The functions on `Y` with indices as values. The index at `y` has the type `c y`. -/
def Typed := {a : Y → I // ∀ y, τ (a y) = c y}

instance [Finite Y] [Finite I] : Finite (Typed τ c) := inferInstanceAs (Finite {a : Y → I // ∀ y, τ (a y) = c y})

instance [Finite Y] [Finite I] : Fintype (Typed τ c) := Fintype.ofFinite _

/-- The number of the indices of the type `a`. -/
def sizes [Finite I] (a : A) : ℕ := Nat.card {i // τ i = a}

end Typed

section Sum

variable [Fintype X] [Fintype K] {I A M : Type*} [Fintype I]

instance : Fintype (Line φ f) := Fintype.ofFinite _

/-- The function on the letters with the given values on the remaining letters and on the closed lines. -/
def fill (b : K → I) (z : Closed φ hf → I) (x : X) : I := Sum.elim b z (lineEquiv φ hf (Quot.mk _ x))

omit [Fintype X] [Fintype K] [Fintype I] in
theorem fill_remaining (b : K → I) (z : Closed φ hf → I) (k : K) : fill φ hf b z (f k) = b k := by
  rw [fill, lineEquiv_remaining, Sum.elim_inl]

omit [Fintype X] [Fintype K] [Fintype I] in
theorem fill_step (b : K → I) (z : Closed φ hf → I) {x : X} (hx : x ∉ Set.range f) :
    fill φ hf b z (φ x) = fill φ hf b z x := by
  rw [fill, fill, show (Quot.mk _ (φ x) : Line φ f) = Quot.mk _ x from (Quot.sound ⟨hx, rfl⟩).symm]

omit [Fintype X] [Fintype K] [Fintype I] in
theorem fill_closed (b : K → I) (z : Closed φ hf → I) (l : Closed φ hf) {x : X} (hx : Quot.mk _ x = l.1) :
    fill φ hf b z x = z l := by
  rw [fill, hx, lineEquiv_closed, Sum.elim_inr]

variable (τ : I → A) (c : X → A)

/-- **The sum over all indices.** Let the type `c` of the index be constant along the lines. The sum over all
functions `a` on the letters with values of these types, which are constant along the lines, is a sum over the
functions on the remaining letters. Every closed line gives a factor, the number of the indices of its type. -/
theorem sum_lines [AddCommMonoid M] (hc : Constant φ f c) (F : Typed τ (c ∘ f) → M) :
    ∑ a : Typed τ c, (if Constant φ f a.1 then F ⟨a.1 ∘ f, fun k => a.2 (f k)⟩ else 0) =
      (∏ l : Closed φ hf, sizes τ (c l.1.out)) • ∑ b, F b := by
  -- the type of a line
  have hl {l : Line φ f} {x : X} (h : Quot.mk _ x = l) : c l.out = c x := by
    have h1 : (Quot.mk _ l.out : Line φ f) = Quot.mk _ x := (Quot.out_eq l).trans h.symm
    exact congrArg (Quot.lift c fun x y h => by rw [h.2, hc x h.1]) h1
  let e : Typed τ (c ∘ f) × (∀ l : Closed φ hf, {i // τ i = c l.1.out}) → Typed τ c := fun p =>
    ⟨fill φ hf p.1.1 fun l => (p.2 l).1, fun x => by
      obtain ⟨s, hs⟩ : ∃ s, lineEquiv φ hf (Quot.mk _ x) = s := ⟨_, rfl⟩
      have h1 := (lineEquiv φ hf).symm_apply_eq.mpr hs.symm
      rw [fill, hs]
      rcases s with k | l
      · rw [Sum.elim_inl, p.1.2 k]
        exact (hl rfl).symm.trans (hl h1.symm)
      · rw [Sum.elim_inr, (p.2 l).2]
        exact hl h1.symm⟩
  have he : Injective e := by
    rintro ⟨b, z⟩ ⟨b', z'⟩ h
    have h1 (x : X) := congrFun (congrArg Subtype.val h) x
    refine Prod.ext (Subtype.ext (funext fun k => ?_)) (funext fun l => Subtype.ext ?_)
    · have h2 := h1 (f k)
      simpa only [e, fill_remaining] using h2
    · have h2 := h1 l.1.out
      simpa only [e, fill_closed φ hf _ _ l (Quot.out_eq _)] using h2
  have h0 : ∑ p : Typed τ (c ∘ f) × (∀ l : Closed φ hf, {i // τ i = c l.1.out}), F p.1 =
      (∏ l : Closed φ hf, sizes τ (c l.1.out)) • ∑ b, F b := by
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
    exact congrArg (· • F b) (Finset.prod_congr rfl fun l _ => Nat.card_eq_fintype_card.symm)
  rw [← h0]
  refine (Fintype.sum_of_injective e he _ _ (fun a ha => ite_eq_right fun h => ha ?_) fun p => ?_).symm
  · -- a function which is constant along the lines
    let g : Line φ f → I := Quot.lift a.1 fun x y hxy => by rw [hxy.2, h x hxy.1]
    refine ⟨(⟨a.1 ∘ f, fun k => a.2 (f k)⟩, fun l => ⟨g l.1, ?_⟩), Subtype.ext (funext fun x => ?_)⟩
    · obtain ⟨x, hx⟩ := Quot.exists_rep l.1
      rw [hl hx, ← hx]
      exact a.2 x
    · change Sum.elim (a.1 ∘ f) (fun l : Closed φ hf => g l.1) (lineEquiv φ hf (Quot.mk _ x)) = g (Quot.mk _ x)
      generalize Quot.mk _ x = l
      obtain ⟨s, rfl⟩ := (lineEquiv φ hf).symm.surjective l
      rw [Equiv.apply_symm_apply]
      rcases s with k | l <;> rfl
  · have h1 : Constant φ f (e p).1 := fun x hx => fill_step φ hf _ _ hx
    rw [ite_eq_left h1]
    exact congrArg F (Subtype.ext (funext fun k => (fill_remaining φ hf _ _ k).symm))

end Sum

/-! ## The number of cycles -/

/-- The number of the functions with values in `Fin N` which are constant along the cycles. -/
theorem card_fixed (N : ℕ) {r : ℕ} (π : Perm (Fin r)) :
    Fintype.card {p : Fin r → Fin N // ∀ s, p (π s) = p s} = N ^ cycleCount π := by
  have h := cycleCount_power N π
  have h1 (p : Fin r → Fin N) : (∏ s, if p s = p (π s) then (1 : ℂ) else 0) =
      if ∀ s, p (π s) = p s then 1 else 0 := by
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
    simp only [Finset.mem_univ, true_implies, eq_comm]
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_boole] at h
  rw [Fintype.card_subtype]
  exact_mod_cast h.symm

/-- **The cycles of `φ`** are those which contain a remaining letter, one for every cycle of `next φ hf`, and the
closed lines. -/
theorem cycleCount_eq {l k : ℕ} (φ : Perm (Fin l)) {f : Fin k → Fin l} (hf : Injective f) :
    cycleCount φ = cycleCount (next φ hf) + Fintype.card (Closed φ hf) := by
  let c : Fin l → Unit := fun _ => ()
  let τ : Fin 2 → Unit := fun _ => ()
  have h := sum_lines φ hf τ c (fun _ _ => rfl)
    (fun b => if ∀ s, b.1 (next φ hf s) = b.1 s then 1 else 0)
  let E {Y : Type} (c : Y → Unit) : Typed τ c ≃ (Y → Fin 2) := Equiv.subtypeUnivEquiv fun a y => rfl
  have h1 : ∑ a : Typed τ c, (if Constant φ f a.1 then
      (if ∀ s, (a.1 ∘ f) (next φ hf s) = (a.1 ∘ f) s then 1 else 0) else 0) = 2 ^ cycleCount φ := by
    rw [← card_fixed 2 φ, Fintype.card_subtype, Finset.card_filter]
    refine Fintype.sum_equiv (E c) _ _ fun a => ?_
    rw [← ite_and]
    refine if_congr ⟨fun ⟨h2, h3⟩ x => ?_, fun h2 => ⟨fun x _ => h2 x, fun s => ?_⟩⟩ rfl rfl
    · by_cases hx : x ∈ Set.range f
      · obtain ⟨s, rfl⟩ := hx
        exact (apply_next φ hf h2 s).trans (h3 s)
      · exact h2 x hx
    · exact (apply_next φ hf (a := a.1) (fun x _ => h2 x) s).symm.trans (h2 (f s))
  have h2 : ∑ b : Typed τ (c ∘ f), (if ∀ s, b.1 (next φ hf s) = b.1 s then 1 else 0) =
      2 ^ cycleCount (next φ hf) := by
    rw [← card_fixed 2 (next φ hf), Fintype.card_subtype, Finset.card_filter]
    exact Fintype.sum_equiv (E (c ∘ f)) _ _ fun b => rfl
  have h3 (l : Closed φ hf) : sizes τ (c l.1.out) = 2 := by
    rw [sizes, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl), Nat.card_eq_fintype_card, Fintype.card_fin]
  replace h := h1.symm.trans h
  rw [h2, Finset.prod_congr rfl fun l _ => h3 l, Finset.prod_const, Finset.card_univ, smul_eq_mul,
    ← pow_add] at h
  rw [Nat.pow_right_injective le_rfl h, add_comm]

end Lines

end HTProof.Strings
end
