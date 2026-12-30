module

public import HTProof.Fields.GradedProduct
public import HTProof.Fields.KoszulOrders
public import HTProof.Strings.Juxtaposition
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic

/-!
# The exponent of the sign of a supertrace

Layer F, for statement M7 of `SPEC.md`, section 8. The signs are written as `(-1)^n` for `n` in `ℤ/2` (`paritySign`).
Let `X` be the finite set of the letters of some words, in an order `r`, and let `π` map each letter to the next one of
its word. Let `y` be the parities of the letters, let `e` be those of the indices of their rows and `f = e ∘ π` those of
the indices of their columns. So the entries of the matrices have the parities `y + e + f`. The exponent
`superExponent r y e f π` is that of the sign of the product of the supertraces in front of the product of the entries,
if both the letters and the entries are written in the order `r`.

* `superExponent_order`: in another order of the letters the sign changes by the signs of Koszul for the letters and for
  the entries.
* `superExponent_sum`, `superExponent_sigma`: for groups of words which are written one after the other the exponents
  are added.
* `superExponent_rotate`: for one word the exponent is `e 0` times one plus the sum of all `y`.
* `superExponent_kept`, `keptPairs_inversions`: for two permutations with the same parities of the columns the
  difference of the exponents is the number of the pairs of letters with odd columns which the two permutations put
  into different orders.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing
open scoped Classical

/-! ## Signs of elements of `ℤ/2` -/

/-- The parity of an even or odd object as an element of `ℤ/2`. -/
def parityBit (b : Bool) : ZMod 2 := if b = true then 1 else 0

/-- **The sign `(-1)^n`** for `n` in `ℤ/2`. -/
def paritySign (n : ZMod 2) : ℂ := if n = 0 then 1 else -1

theorem paritySign_zero : paritySign 0 = 1 := ite_eq_left rfl

theorem paritySign_one : paritySign 1 = -1 := ite_eq_right (by decide)

theorem bit_cases (n : ZMod 2) : n = 0 ∨ n = 1 := by
  revert n
  decide

theorem paritySign_add (m n : ZMod 2) : paritySign (m + n) = paritySign m * paritySign n := by
  rcases bit_cases m with rfl | rfl <;> rcases bit_cases n with rfl | rfl
  · rw [add_zero, paritySign_zero, one_mul]
  · rw [zero_add, paritySign_zero, one_mul]
  · rw [add_zero, paritySign_zero, mul_one]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, paritySign_zero, paritySign_one]
    norm_num

theorem paritySign_mul_self (n : ZMod 2) : paritySign n * paritySign n = 1 := by
  rw [← paritySign_add, CharTwo.add_self_eq_zero, paritySign_zero]

theorem paritySign_sum {J : Type*} (s : Finset J) (n : J → ZMod 2) :
    paritySign (∑ j ∈ s, n j) = ∏ j ∈ s, paritySign (n j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, paritySign_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, paritySign_add, ih]

theorem paritySign_cast (n : ℕ) : paritySign n = (-1 : ℂ) ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, paritySign_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, paritySign_add, ih, paritySign_one, pow_succ]

theorem paritySign_injective : Function.Injective paritySign := fun m n h => by
  rcases bit_cases m with rfl | rfl <;> rcases bit_cases n with rfl | rfl
  · rfl
  · rw [paritySign_zero, paritySign_one] at h
    norm_num at h
  · rw [paritySign_zero, paritySign_one] at h
    norm_num at h
  · rfl

theorem parityBit_eq_one {b : Bool} : parityBit b = 1 ↔ b = true := by cases b <;> decide

theorem parityBit_xor (b c : Bool) : parityBit (xor b c) = parityBit b + parityBit c := by
  cases b <;> cases c <;> decide

theorem parityBit_toNat (b : Bool) : ((b.toNat : ℕ) : ZMod 2) = parityBit b := by cases b <;> decide

/-! ## Sums over pairs -/

section Pairs

variable {X : Type} [Fintype X]

/-- A symmetric function of two letters which is zero for equal letters has the sum zero in `ℤ/2`. -/
theorem sum_symmetric (G : X → X → ZMod 2) (h : ∀ u v, G u v = G v u) (h0 : ∀ u, G u u = 0) :
    ∑ u, ∑ v, G u v = 0 := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun x _ => x.swap) (fun x _ => ?_) (fun x _ hx h1 => hx ?_)
    (fun _ _ => Finset.mem_univ _) fun x _ => x.swap_swap
  · rw [Prod.fst_swap, Prod.snd_swap, h x.2, CharTwo.add_self_eq_zero]
  · have h2 : x.2 = x.1 := congrArg Prod.fst h1
    rw [h2, h0]

/-- The number `1` if `u` is before `v`, and `0` if not. -/
def before (r : X → X → Prop) (u v : X) : ZMod 2 := if r u v then 1 else 0

/-- Of two different letters exactly one is before the other. -/
def IsOrder (r : X → X → Prop) : Prop := (∀ u, ¬r u u) ∧ ∀ u v, u ≠ v → (r v u ↔ ¬r u v)

omit [Fintype X] in
theorem before_congr {X' : Type} {r : X → X → Prop} {r' : X' → X' → Prop} {u v : X} {u' v' : X'}
    (h : r u v ↔ r' u' v') : before r u v = before r' u' v' := by
  unfold before
  by_cases h1 : r u v
  · rw [ite_eq_left h1, ite_eq_left (h.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (h.not.mp h1)]

omit [Fintype X] in
theorem before_self {r : X → X → Prop} (hr : IsOrder r) (u : X) : before r u u = 0 := ite_eq_right (hr.1 u)

omit [Fintype X] in
theorem before_swap {r : X → X → Prop} (hr : IsOrder r) {u v : X} (h : u ≠ v) :
    before r v u = 1 + before r u v := by
  unfold before
  by_cases h1 : r u v
  · rw [ite_eq_right ((hr.2 u v h).not.mpr (not_not.mpr h1)), ite_eq_left h1]
    decide
  · rw [ite_eq_left ((hr.2 u v h).mpr h1), ite_eq_right h1]
    decide

omit [Fintype X] in
theorem IsOrder.comap {X' : Type} {r : X → X → Prop} (hr : IsOrder r) {g : X' → X} (hg : Function.Injective g) :
    IsOrder fun u v => r (g u) (g v) :=
  ⟨fun u => hr.1 (g u), fun _ _ h => hr.2 _ _ (hg.ne h)⟩

theorem isOrder_lt {X : Type} [LinearOrder X] : IsOrder (X := X) (· < ·) :=
  ⟨lt_irrefl, fun _ _ h => ⟨fun h1 => h1.not_gt, fun h1 => (lt_or_gt_of_ne h).resolve_left h1⟩⟩

/-- The number of the pairs of odd letters whose order is different for `r` and `r'`, in `ℤ/2`. -/
def inversions (r r' : X → X → Prop) (a : X → ZMod 2) : ZMod 2 :=
  ∑ u, ∑ v, before r u v * before r' v u * (a u * a v)

/-- The polarization of the number of inversions. -/
def crossings (r r' : X → X → Prop) (a b : X → ZMod 2) : ZMod 2 :=
  ∑ u, ∑ v, (before r u v + before r' u v) * (a u * b v)

variable {r r' : X → X → Prop} (hr : IsOrder r) (hr' : IsOrder r')
include hr hr'

theorem inversions_add (a b : X → ZMod 2) :
    inversions r r' (a + b) = inversions r r' a + inversions r r' b + crossings r r' a b := by
  rw [← CharTwo.add_eq_zero]
  simp only [inversions, crossings, ← Finset.sum_add_distrib]
  refine sum_symmetric _ (fun u v => ?_) fun u => ?_
  · by_cases h : u = v
    · rw [h]
    · rw [before_swap hr h, before_swap hr' h, Pi.add_apply, Pi.add_apply]
      generalize before r u v = p, before r' u v = p', a u = a₁, a v = a₂, b u = b₁, b v = b₂
      revert p p' a₁ a₂ b₁ b₂
      decide
  · rw [before_self hr, before_self hr']
    ring

omit [Fintype X] in
theorem before_add (u v : X) : before r u v + before r' u v = before r v u + before r' v u := by
  by_cases h : u = v
  · rw [h]
  · rw [before_swap hr h, before_swap hr' h]
    generalize before r u v = p, before r' u v = p'
    revert p p'
    decide

end Pairs

/-! ## The exponent -/

section Exponent

variable {X : Type} [Fintype X]

/-- The number of the pairs of letters with odd columns whose order is preserved by `π`. -/
def keptPairs (r : X → X → Prop) (f : X → ZMod 2) (π : X → X) : ZMod 2 :=
  ∑ u, ∑ v, before r u v * before r (π u) (π v) * (f u * f v)

/-- **The exponent of the sign of a supertrace**, for the letters with the parities `y` in the order `r`, for the
parities `e` of the indices of the rows and `f` of the indices of the columns, and for the map `π` to the next letter.
-/
def superExponent (r : X → X → Prop) (y e f : X → ZMod 2) (π : X → X) : ZMod 2 :=
  keptPairs r f π + ∑ u, ∑ v, (1 + before r v u) * (e u * f v) + ∑ t, y t * (e t + ∑ u, before r u t * (e u + f u))

variable {r r' : X → X → Prop} (hr : IsOrder r) (hr' : IsOrder r') {y e f : X → ZMod 2}

include hr hr' in
/-- **The exponent for another order of the letters.** -/
theorem superExponent_order (π : Perm X) (hf : ∀ u, f u = e (π u)) :
    superExponent r y e f π + superExponent r' y e f π = inversions r r' y + inversions r r' (y + (e + f)) := by
  have h1 : keptPairs r f π + keptPairs r' f π = inversions r r' f + inversions r r' e := by
    have h2 : inversions r r' e =
        ∑ u, ∑ v, before r (π u) (π v) * before r' (π v) (π u) * (f u * f v) := by
      rw [inversions, ← Equiv.sum_comp π]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Equiv.sum_comp π]
      exact Finset.sum_congr rfl fun v _ => by rw [hf, hf]
    rw [← CharTwo.add_eq_zero, h2]
    simp only [keptPairs, inversions, ← Finset.sum_add_distrib]
    refine sum_symmetric _ (fun u v => ?_) fun u => ?_
    · by_cases h : u = v
      · rw [h]
      · rw [before_swap hr h, before_swap hr' h, before_swap hr (π.injective.ne h), before_swap hr' (π.injective.ne h)]
        generalize before r u v = p, before r' u v = p', before r (π u) (π v) = s, before r' (π u) (π v) = s',
          f u = a, f v = b
        revert p p' s s' a b
        decide
    · rw [before_self hr, before_self hr', before_self hr]
      ring
  have h3 : ∑ u, ∑ v, (1 + before r v u) * (e u * f v) + ∑ u, ∑ v, (1 + before r' v u) * (e u * f v) =
      crossings r r' e f := by
    simp only [crossings, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [before_add hr hr' u v]
    generalize before r v u = p, before r' v u = p', e u = a, f v = b
    revert p p' a b
    decide
  have h4 : ∑ t, y t * (e t + ∑ u, before r u t * (e u + f u)) + ∑ t, y t * (e t + ∑ u, before r' u t * (e u + f u)) =
      crossings r r' y (e + f) := by
    rw [← Finset.sum_add_distrib, crossings]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h5 : ∑ u, (before r t u + before r' t u) * (y t * (e + f) u) =
        y t * (∑ u, before r u t * (e u + f u) + ∑ u, before r' u t * (e u + f u)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [before_add hr hr' t u, Pi.add_apply]
      ring
    rw [h5]
    generalize ∑ u, before r u t * (e u + f u) = p, ∑ u, before r' u t * (e u + f u) = p', y t = a, e t = b
    revert p p' a b
    decide
  rw [inversions_add hr hr', inversions_add hr hr' e f]
  unfold superExponent
  linear_combination h1 + h3 + h4 + (0 : ZMod 2) * CharTwo.two_eq_zero (R := ZMod 2) -
    inversions r r' y * CharTwo.two_eq_zero (R := ZMod 2)

/-- **Another permutation with the same parities of the columns.** -/
theorem superExponent_kept (π π' : X → X) :
    superExponent r y e f π + superExponent r y e f π' = keptPairs r f π + keptPairs r f π' := by
  unfold superExponent
  linear_combination (∑ u, ∑ v, (1 + before r v u) * (e u * f v) +
    ∑ t, y t * (e t + ∑ u, before r u t * (e u + f u))) * CharTwo.two_eq_zero (R := ZMod 2)

include hr in
/-- The difference is the number of the inversions of `π π'⁻¹` between the letters with odd rows. -/
theorem keptPairs_inversions (π π' : Perm X) (h' : ∀ u, f u = e (π' u)) :
    keptPairs r f π + keptPairs r f π' = inversions r (fun u v => r (π (π'.symm u)) (π (π'.symm v))) e := by
  have h2 : inversions r (fun u v => r (π (π'.symm u)) (π (π'.symm v))) e =
      ∑ u, ∑ v, before r (π' u) (π' v) * before r (π v) (π u) * (f u * f v) := by
    rw [inversions, ← Equiv.sum_comp π']
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp π']
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [h', h', show before (fun u v => r (π (π'.symm u)) (π (π'.symm v))) (π' v) (π' u) = before r (π v) (π u) from
      before_congr (by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])]
  rw [← CharTwo.add_eq_zero, h2]
  simp only [keptPairs, ← Finset.sum_add_distrib]
  refine sum_symmetric _ (fun u v => ?_) fun u => ?_
  · by_cases h : u = v
    · rw [h]
    · rw [before_swap hr h, before_swap hr (π.injective.ne h), before_swap hr (π'.injective.ne h)]
      generalize before r u v = p, before r (π u) (π v) = s, before r (π' u) (π' v) = s', f u = a, f v = b
      revert p s s' a b
      decide
  · rw [before_self hr, before_self hr]
    ring

/-- The exponent does not depend on the names of the letters. -/
theorem superExponent_equiv {X' : Type} [Fintype X'] (g : X' ≃ X) {π : X → X} {π' : X' → X'}
    (h : ∀ u, g (π' u) = π (g u)) :
    superExponent (fun u v => r (g u) (g v)) (y ∘ g) (e ∘ g) (f ∘ g) π' = superExponent r y e f π := by
  have h1 (u v : X') : before (fun u v => r (g u) (g v)) u v = before r (g u) (g v) := rfl
  unfold superExponent keptPairs
  simp only [h1, h, Function.comp_apply]
  congr 1
  · congr 1
    · rw [← g.sum_comp]
      exact Finset.sum_congr rfl fun u _ => (g.sum_comp fun v => before r (g u) v * before r (π (g u)) (π v) *
        (f (g u) * f v))
    · rw [← g.sum_comp]
      exact Finset.sum_congr rfl fun u _ => (g.sum_comp fun v => (1 + before r v (g u)) * (e (g u) * f v))
  · rw [← g.sum_comp]
    exact Finset.sum_congr rfl fun t _ => congrArg (fun z => y (g t) * (e (g t) + z))
      (g.sum_comp fun u => before r u (g t) * (e u + f u))

/-- **Two groups of words one after the other.** The order `R` puts all letters of the first group before those of the
second one. -/
theorem superExponent_sum {M K : Type} [Fintype M] [Fintype K] {R : M ⊕ K → M ⊕ K → Prop} {r : M → M → Prop}
    {s : K → K → Prop} (h1 : ∀ u v, R (.inl u) (.inl v) ↔ r u v) (h2 : ∀ u v, R (.inr u) (.inr v) ↔ s u v)
    (h3 : ∀ u v, R (.inl u) (.inr v) ∧ ¬R (.inr v) (.inl u)) (y e f : M ⊕ K → ZMod 2) (π : M → M) (π' : K → K)
    (h : ∑ u, f (.inl u) = ∑ u, e (.inl u)) : superExponent R y e f (Sum.map π π') =
      superExponent r (y ∘ .inl) (e ∘ .inl) (f ∘ .inl) π + superExponent s (y ∘ .inr) (e ∘ .inr) (f ∘ .inr) π' := by
  have k1 (u v : M) : before R (.inl u) (.inl v) = before r u v := before_congr (h1 u v)
  have k2 (u v : K) : before R (.inr u) (.inr v) = before s u v := before_congr (h2 u v)
  have k3 (u : M) (v : K) : before R (.inl u) (.inr v) = 1 := ite_eq_left (h3 u v).1
  have k4 (u : M) (v : K) : before R (.inr v) (.inl u) = 0 := ite_eq_right (h3 u v).2
  have h5 : ∑ u, (e (.inl u) + f (.inl u)) = 0 := by
    rw [Finset.sum_add_distrib, h, CharTwo.add_self_eq_zero]
  have h6 : ∑ u : M, ∑ v : K, f (.inl u) * f (.inr v) = ∑ u : M, ∑ v : K, e (.inl u) * f (.inr v) := by
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, h]
  unfold superExponent keptPairs
  simp only [Fintype.sum_sum_type, Sum.map_inl, Sum.map_inr, k1, k2, k3, k4, mul_one, one_mul, mul_zero, zero_mul,
    add_zero, zero_add, Finset.sum_const_zero, h5, h6, Finset.sum_add_distrib, Function.comp_apply,
    show (1 : ZMod 2) + 1 = 0 by decide]
  linear_combination (∑ u : M, ∑ v : K, e (.inl u) * f (.inr v)) * CharTwo.two_eq_zero (R := ZMod 2)

/-- **Several groups of words one after the other.** The groups are numbered by the elements `a` of an ordered set. -/
theorem superExponent_sigma {C : Type} [Fintype C] [LinearOrder C] {Z : C → Type} [∀ a, Fintype (Z a)]
    {R : (Σ a, Z a) → (Σ a, Z a) → Prop} {s : ∀ a, Z a → Z a → Prop} (h1 : ∀ a u v, R ⟨a, u⟩ ⟨a, v⟩ ↔ s a u v)
    (h2 : ∀ a b u v, a < b → R ⟨a, u⟩ ⟨b, v⟩ ∧ ¬R ⟨b, v⟩ ⟨a, u⟩) (y e f : (Σ a, Z a) → ZMod 2) (π : ∀ a, Z a → Z a)
    (h : ∀ a, ∑ u, f ⟨a, u⟩ = ∑ u, e ⟨a, u⟩) : superExponent R y e f (fun x => ⟨x.1, π x.1 x.2⟩) =
      ∑ a, superExponent (s a) (fun u => y ⟨a, u⟩) (fun u => e ⟨a, u⟩) (fun u => f ⟨a, u⟩) (π a) := by
  have k1 (a) (u v : Z a) : before R ⟨a, u⟩ ⟨a, v⟩ = before (s a) u v := before_congr (h1 a u v)
  -- the terms with letters of two groups
  let K (a b : C) : ZMod 2 := ∑ u : Z a, ∑ v : Z b,
    before R ⟨a, u⟩ ⟨b, v⟩ * before R ⟨a, π a u⟩ ⟨b, π b v⟩ * (f ⟨a, u⟩ * f ⟨b, v⟩)
  let E (a b : C) : ZMod 2 := ∑ u : Z a, ∑ v : Z b, (1 + before R ⟨b, v⟩ ⟨a, u⟩) * (e ⟨a, u⟩ * f ⟨b, v⟩)
  have h3 {a b : C} (hab : a ≠ b) : K a b + E a b = 0 := by
    rcases lt_or_gt_of_ne hab with hab | hab
    · have k3 (u : Z a) (v : Z b) : before R ⟨a, u⟩ ⟨b, v⟩ = 1 := ite_eq_left (h2 a b u v hab).1
      have k4 (u : Z a) (v : Z b) : before R ⟨b, v⟩ ⟨a, u⟩ = 0 := ite_eq_right (h2 a b u v hab).2
      simp only [K, E, k3, k4, mul_one, one_mul, add_zero]
      rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, h, CharTwo.add_self_eq_zero]
    · have k3 (u : Z a) (v : Z b) : before R ⟨b, v⟩ ⟨a, u⟩ = 1 := ite_eq_left (h2 b a v u hab).1
      have k4 (u : Z a) (v : Z b) : before R ⟨a, u⟩ ⟨b, v⟩ = 0 := ite_eq_right (h2 b a v u hab).2
      simp only [K, E, k3, k4, zero_mul, show (1 : ZMod 2) + 1 = 0 by decide, Finset.sum_const_zero, add_zero]
  have h4 : ∑ a, ∑ b, K a b + ∑ a, ∑ b, E a b = ∑ a, (K a a + E a a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun b _ hb => h3 hb.symm]
  have h5 (b : C) (t : Z b) : ∑ x : Σ a, Z a, before R x ⟨b, t⟩ * (e x + f x) =
      ∑ u, before (s b) u t * (e ⟨b, u⟩ + f ⟨b, u⟩) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun a _ ha => ?_]
    · exact Finset.sum_congr rfl fun u _ => by rw [k1]
    · have h6 : ∑ u : Z a, (e ⟨a, u⟩ + f ⟨a, u⟩) = 0 := by
        rw [Finset.sum_add_distrib, h, CharTwo.add_self_eq_zero]
      rcases lt_or_gt_of_ne ha with hab | hab
      · have k3 (u : Z a) : before R ⟨a, u⟩ ⟨b, t⟩ = 1 := ite_eq_left (h2 a b u t hab).1
        simp only [k3, one_mul, h6]
      · have k3 (u : Z a) : before R ⟨a, u⟩ ⟨b, t⟩ = 0 := ite_eq_right (h2 b a t u hab).2
        simp only [k3, zero_mul, Finset.sum_const_zero]
  have h6 : keptPairs R f (fun x => ⟨x.1, π x.1 x.2⟩) = ∑ a, ∑ b, K a b := by
    rw [keptPairs, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun a _ =>
      (Finset.sum_congr rfl fun u _ => Fintype.sum_sigma _).trans Finset.sum_comm
  have h7 : ∑ u, ∑ v, (1 + before R v u) * (e u * f v) = ∑ a, ∑ b, E a b := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun a _ =>
      (Finset.sum_congr rfl fun u _ => Fintype.sum_sigma _).trans Finset.sum_comm
  rw [superExponent, h6, h7, h4, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [superExponent, keptPairs, K, E, k1, h5]

/-- **One word.** For the cyclic permutation of all letters the exponent is the parity of the index of the first row,
times one plus the sum of the parities of the letters. -/
theorem superExponent_rotate {k : ℕ} (y e f : Fin (k + 1) → ZMod 2) (hf : ∀ u, f u = e (finRotate (k + 1) u)) :
    superExponent (· < ·) y e f (finRotate (k + 1)) = e 0 * (1 + ∑ t, y t) := by
  have h1 (u : Fin k) : f u.castSucc = e u.succ := by rw [hf, finRotate_apply, Fin.coeSucc_eq_succ]
  have h2 : f (Fin.last k) = e 0 := by rw [hf, finRotate_last]
  have h3 (u : Fin k) : finRotate (k + 1) u.castSucc = u.succ := by rw [finRotate_apply, Fin.coeSucc_eq_succ]
  -- the sum of the changes of the parities before a letter
  have h4 (t : Fin (k + 1)) : ∑ u, before (· < ·) u t * (e u + f u) = e 0 + e t := by
    induction t using Fin.induction with
    | zero =>
      rw [CharTwo.add_self_eq_zero]
      exact Finset.sum_eq_zero fun u _ => by rw [show before (· < ·) u 0 = 0 from ite_eq_right (Fin.not_lt_zero u),
        zero_mul]
    | succ t ih =>
      have h5 (u : Fin (k + 1)) : before (· < ·) u t.succ =
          before (· < ·) u t.castSucc + if u = t.castSucc then 1 else 0 := by
        by_cases h6 : u = t.castSucc
        · rw [ite_eq_left h6, h6, before_self isOrder_lt, zero_add]
          exact ite_eq_left Fin.castSucc_lt_succ
        · rw [ite_eq_right h6, add_zero]
          refine before_congr ⟨fun h7 => ?_, fun h7 => h7.trans Fin.castSucc_lt_succ⟩
          exact lt_of_le_of_ne (Fin.le_castSucc_iff.mpr h7) h6
      simp only [h5, add_mul, Finset.sum_add_distrib, ih, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, h1]
      linear_combination (e t.castSucc) * CharTwo.two_eq_zero (R := ZMod 2)
  have h5 : ∑ t, y t * (e t + ∑ u, before (· < ·) u t * (e u + f u)) = e 0 * ∑ t, y t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [h4]
    linear_combination (y t * e t) * CharTwo.two_eq_zero (R := ZMod 2)
  -- the pairs of letters
  let S : ZMod 2 := ∑ u : Fin k, ∑ v : Fin k, before (· < ·) u v * (e u.succ * e v.succ)
  have h6 : keptPairs (· < ·) f (finRotate (k + 1)) = S := by
    have h9 : ∑ v, before (· < ·) (Fin.last k) v * before (· < ·) (finRotate (k + 1) (Fin.last k))
        (finRotate (k + 1) v) * (f (Fin.last k) * f v) = 0 := Finset.sum_eq_zero fun v _ => by
      rw [show before (· < ·) (Fin.last k) v = 0 from ite_eq_right (Fin.le_last v).not_gt, zero_mul, zero_mul]
    rw [keptPairs, Fin.sum_univ_castSucc, h9, add_zero]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fin.sum_univ_castSucc, finRotate_last, show before (· < ·) (finRotate (k + 1) u.castSucc) 0 = 0 from
      ite_eq_right (Fin.not_lt_zero _), mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [h3, h3, h1, h1, show before (· < ·) u.castSucc v.castSucc = before (· < ·) u v from before_congr Iff.rfl,
      show before (· < ·) u.succ v.succ = before (· < ·) u v from before_congr Fin.succ_lt_succ_iff]
    generalize before (· < ·) u v = p, e u.succ = a, e v.succ = b
    revert p a b
    decide
  have h7 : ∑ u, ∑ v, (1 + before (· < ·) v u) * (e u * f v) = S + e 0 := by
    have h8 (u : Fin (k + 1)) : ∑ v, (1 + before (· < ·) v u) * (e u * f v) =
        ∑ v : Fin k, (1 + before (· < ·) v.castSucc u) * (e u * e v.succ) + e u * e 0 := by
      rw [Fin.sum_univ_castSucc, h2, show before (· < ·) (Fin.last k) u = 0 from ite_eq_right (Fin.le_last u).not_gt,
        add_zero, one_mul]
      exact congrArg (· + _) (Finset.sum_congr rfl fun v _ => by rw [h1])
    simp only [h8]
    rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun u => e u * e 0)]
    have h9 (v : Fin k) : before (· < ·) v.castSucc 0 = 0 := ite_eq_right (Fin.not_lt_zero _)
    have h10 : ∑ u : Fin k, ∑ v : Fin k, (1 + before (· < ·) v.castSucc u.succ) * (e u.succ * e v.succ) = S := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      refine congrArg (· * _) ?_
      by_cases h : u < v
      · rw [show before (· < ·) u v = 1 from ite_eq_left h, show before (· < ·) v.castSucc u.succ = 0 from
          ite_eq_right (Fin.not_lt.mpr (Fin.succ_le_castSucc_iff.mpr h)), add_zero]
      · rw [show before (· < ·) u v = 0 from ite_eq_right h, show before (· < ·) v.castSucc u.succ = 1 from
          ite_eq_left (Fin.castSucc_lt_succ_iff.mpr (not_lt.mp h))]
        decide
    simp only [h9, add_zero, one_mul, h10]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    generalize ∑ v : Fin k, e v.succ = p, e 0 = a
    revert p a
    generalize S = s
    revert s
    decide
  rw [superExponent, h6, h7, h5]
  linear_combination S * CharTwo.two_eq_zero (R := ZMod 2)

/-- **A word with two letters.** -/
theorem superExponent_pair {s : Bool → Bool → Prop} (hs : ∀ a b, s a b ↔ a = false ∧ b = true) (y e f : Bool → ZMod 2)
    (h : ∀ a, f a = e (!a)) : superExponent s y e f not = e false * (1 + (y false + y true)) := by
  have h1 (a b) : before s a b = if a = false ∧ b = true then 1 else 0 := by
    unfold before
    by_cases h2 : s a b
    · rw [ite_eq_left h2, ite_eq_left ((hs a b).mp h2)]
    · rw [ite_eq_right h2, ite_eq_right ((hs a b).not.mp h2)]
  unfold superExponent keptPairs
  simp only [h1, h, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  generalize y false = a, y true = b, e false = c, e true = d
  revert a b c d
  decide

end Exponent

end HTProof.Uniform
end
