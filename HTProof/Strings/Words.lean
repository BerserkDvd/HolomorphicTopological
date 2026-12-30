module

public import HTProof.Point.Variables

/-!
# Cyclic words in even and odd letters

For section 8 of `SPEC.md`. The letters `i : I` are even or odd, and `deg w` is the
number of odd letters of a word `w`. For a function `g` of words, `turn g` is its value after the
first letter of the word is moved to the end, with the sign `(-1)^(|i| |u|)` of Koszul for the word
`i u`. A function with `turn g = g` is a function of cyclic words (`IsCyclic`). The sum `around g`
over all rotations of a word is cyclic for every `g` (`around_cyclic`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Point
open Pairing.Koszul (negOne_sq)

variable {I : Type} (odd : I → Bool)

/-- The number of odd letters of a word. -/
def deg (w : List I) : ℕ := (w.map (par odd)).sum

@[simp] theorem deg_nil : deg odd [] = 0 := rfl

@[simp] theorem deg_cons (i : I) (w : List I) : deg odd (i :: w) = par odd i + deg odd w := by
  simp [deg]

@[simp] theorem deg_append (u v : List I) : deg odd (u ++ v) = deg odd u + deg odd v := by
  simp [deg]

/-- Signs with exponents of the same parity are equal. -/
theorem sign_congr {a b : ℕ} (h : Even (a + b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  rcases Nat.even_or_odd a with ha | ha
  · rw [ha.neg_one_pow, ((Nat.even_add.mp h).mp ha).neg_one_pow]
  · have hb : Odd b := Nat.not_even_iff_odd.mp fun hb =>
      Nat.not_even_iff_odd.mpr ha ((Nat.even_add.mp h).mpr hb)
    rw [ha.neg_one_pow, hb.neg_one_pow]

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The value of a function of words after the first letter is moved to the end. -/
def turn (g : List I → M) : List I → M
  | [] => g []
  | i :: u => (-1 : ℂ) ^ (par odd i * deg odd u) • g (u ++ [i])

@[simp] theorem turn_nil (g : List I → M) : turn odd g [] = g [] := rfl

theorem turn_cons (g : List I → M) (i : I) (u : List I) :
    turn odd g (i :: u) = (-1 : ℂ) ^ (par odd i * deg odd u) • g (u ++ [i]) := rfl

/-- Move the letters of `u` to the end one after the other. -/
theorem turn_iterate (g : List I → M) (u v : List I) : (turn odd)^[u.length] g (u ++ v) =
    (-1 : ℂ) ^ (deg odd u * deg odd v) • g (v ++ u) := by
  induction u generalizing v with
  | nil => simp
  | cons i u ih =>
    rw [List.length_cons, Function.iterate_succ_apply', List.cons_append, turn_cons,
      List.append_assoc, ih, smul_smul, ← pow_add]
    simp only [List.append_assoc, List.singleton_append, deg_append, deg_cons, deg_nil, add_zero]
    refine congrArg (· • _) (sign_congr ?_)
    exact ⟨par odd i * deg odd u + par odd i * deg odd v + deg odd u * deg odd v, by ring⟩

/-- After a full turn the sign is one. -/
theorem turn_length (g : List I → M) (w : List I) : (turn odd)^[w.length] g w = g w := by
  simpa using turn_iterate odd g w []

/-- The functions of cyclic words: a rotation of the word gives the sign of Koszul. -/
def IsCyclic (g : List I → M) : Prop := turn odd g = g

variable {odd}

theorem IsCyclic.append {g : List I → M} (hg : IsCyclic odd g) (u v : List I) :
    g (u ++ v) = (-1 : ℂ) ^ (deg odd u * deg odd v) • g (v ++ u) := by
  rw [← turn_iterate, Function.iterate_fixed hg]

theorem isCyclic_iff {g : List I → M} : IsCyclic odd g ↔
    ∀ i u, g (i :: u) = (-1 : ℂ) ^ (par odd i * deg odd u) • g (u ++ [i]) := by
  refine ⟨fun h i u => (congrFun h (i :: u)).symm, fun h => funext fun w => ?_⟩
  cases w with
  | nil => rfl
  | cons i u => exact (h i u).symm

theorem turn_map (f : M →ₗ[ℂ] N) (g : List I → M) : turn odd (f ∘ g) = f ∘ turn odd g := by
  funext w
  cases w with
  | nil => rfl
  | cons i u => simp [turn_cons]

theorem IsCyclic.map {g : List I → M} (hg : IsCyclic odd g) (f : M →ₗ[ℂ] N) :
    IsCyclic odd (f ∘ g) := by
  rw [IsCyclic, turn_map, hg]

theorem IsCyclic.smul {g : List I → M} (hg : IsCyclic odd g) (c : ℂ) :
    IsCyclic odd fun w => c • g w :=
  isCyclic_iff.mpr fun i u => by rw [isCyclic_iff.mp hg, smul_comm]

variable (odd)

/-- The sum over the rotations of a word. -/
def around (g : List I → M) (w : List I) : M :=
  ∑ p ∈ Finset.range w.length, (turn odd)^[p] g w

@[simp] theorem around_nil (g : List I → M) : around odd g [] = 0 := rfl

/-- The rotations of a word, with their signs. -/
theorem around_apply (g : List I → M) (w : List I) : around odd g w =
    ∑ p ∈ Finset.range w.length, (-1 : ℂ) ^ (deg odd (w.take p) * deg odd (w.drop p)) •
      g (w.drop p ++ w.take p) := by
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := turn_iterate odd g (w.take p) (w.drop p)
  rwa [List.take_append_drop, List.length_take, min_eq_left (Finset.mem_range.mp hp).le] at h

/-- The sum over the rotations is a function of cyclic words. -/
theorem around_cyclic (g : List I → M) : IsCyclic odd (around odd g) := by
  refine isCyclic_iff.mpr fun i u => ?_
  have h (p : ℕ) : (-1 : ℂ) ^ (par odd i * deg odd u) • (turn odd)^[p] g (u ++ [i]) =
      (turn odd)^[p + 1] g (i :: u) := by
    rw [Function.iterate_succ_apply', turn_cons]
  have hl : (turn odd)^[u.length + 1] g (i :: u) = g (i :: u) := turn_length odd g (i :: u)
  simp only [around, List.length_append, List.length_cons, List.length_nil, Finset.smul_sum, h]
  rw [zero_add, Finset.sum_range_succ', Finset.sum_range_succ, hl]
  rfl

theorem around_map (f : M →ₗ[ℂ] N) (g : List I → M) (w : List I) :
    around odd (f ∘ g) w = f (around odd g w) := by
  have h (p : ℕ) : (turn odd)^[p] (f ∘ g) = f ∘ (turn odd)^[p] g := by
    induction p with
    | zero => rfl
    | succ p ih => rw [Function.iterate_succ_apply', ih, turn_map, Function.iterate_succ_apply']
  simp only [around, h, Function.comp_apply, map_sum]

theorem around_add (g g' : List I → M) (w : List I) :
    around odd (g + g') w = around odd g w + around odd g' w := by
  simp only [around_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem around_smul (c : ℂ) (g : List I → M) (w : List I) :
    around odd (c • g) w = c • around odd g w := by
  simp only [around_apply, Pi.smul_apply, Finset.smul_sum, smul_comm c]

theorem around_sum {α : Type*} (s : Finset α) (g : α → List I → M) (w : List I) :
    around odd (fun w => ∑ a ∈ s, g a w) w = ∑ a ∈ s, around odd (g a) w := by
  simp only [around_apply, Finset.smul_sum]
  exact Finset.sum_comm

variable {odd}

/-- All rotations of a word have the same value for a function of cyclic words. -/
theorem IsCyclic.around {g : List I → M} (hg : IsCyclic odd g) (w : List I) :
    Strings.around odd g w = (w.length : ℂ) • g w := by
  simp only [Strings.around, Function.iterate_fixed hg, Finset.sum_const, Finset.card_range,
    Nat.cast_smul_eq_nsmul]

end HTProof.Strings
end
