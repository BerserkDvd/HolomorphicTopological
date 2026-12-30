module

public import HTProof.Strings.Algebra
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# Splitting and joining words

For section 8 of `SPEC.md`. A symmetric matrix `κ i j` pairs letters of different
parities (`Kernel`). It defines two operators on the algebra of cyclic words.

* `splitting κ` is a derivation. On a word it removes two letters `a^i`, `a^j` with the factor
  `κ i j`, and the two arcs between them become two words (`splitting_word`, `split`).
* `joining κ` is zero on scalars and on single words. On a product of two words it removes a letter
  from each, and what remains becomes one word (`joining_words`, `join`). It is an operator of
  second order: its failure to be a derivation, `bracket κ x y`, is a derivation in `y`
  (`joining_mul`, `bracket_mul`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Point (par)
open Pairing.Koszul (negOne_sq)

variable {I : Type} {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-! ## Cutting a word at a letter -/

/-- The sum of `F x j y` over the ways to write a word as `x j y` with a letter `j`. -/
def cuts : (List I → I → List I → M) → List I → M
  | _, [] => 0
  | F, i :: w => F [] i w + cuts (fun x => F (i :: x)) w

omit [Module ℂ M] in
@[simp] theorem cuts_nil (F : List I → I → List I → M) : cuts F [] = 0 := rfl

omit [Module ℂ M] in
theorem cuts_cons (F : List I → I → List I → M) (i : I) (w : List I) :
    cuts F (i :: w) = F [] i w + cuts (fun x => F (i :: x)) w := rfl

omit [Module ℂ M] in
theorem cuts_congr {F G : List I → I → List I → M} {w : List I}
    (h : ∀ x j y, w = x ++ j :: y → F x j y = G x j y) : cuts F w = cuts G w := by
  induction w generalizing F G with
  | nil => rfl
  | cons i w ih =>
    rw [cuts_cons, cuts_cons, h [] i w rfl, ih fun x j y hw => h (i :: x) j y (by rw [hw]; rfl)]

omit [Module ℂ M] in
theorem cuts_add (F G : List I → I → List I → M) (w : List I) :
    cuts (fun x j y => F x j y + G x j y) w = cuts F w + cuts G w := by
  induction w generalizing F G with
  | nil => simp
  | cons i w ih => rw [cuts_cons, cuts_cons, cuts_cons, ih]; abel

theorem cuts_map (f : M →ₗ[ℂ] N) (F : List I → I → List I → M) (w : List I) :
    f (cuts F w) = cuts (fun x j y => f (F x j y)) w := by
  induction w generalizing F with
  | nil => simp
  | cons i w ih => rw [cuts_cons, cuts_cons, map_add, ih]

theorem cuts_smul (c : ℂ) (F : List I → I → List I → M) (w : List I) :
    cuts (fun x j y => c • F x j y) w = c • cuts F w :=
  (cuts_map (c • LinearMap.id) F w).symm

theorem cuts_zero (w : List I) : cuts (fun _ _ _ => (0 : M)) w = 0 := by
  simpa using cuts_smul (0 : ℂ) (fun _ _ _ => (0 : M)) w

theorem cuts_sum {α : Type*} (s : Finset α) (F : α → List I → I → List I → M) (w : List I) :
    cuts (fun x j y => ∑ a ∈ s, F a x j y) w = ∑ a ∈ s, cuts (F a) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cuts_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, cuts_add, ih]

omit [Module ℂ M] in
theorem sum_take_drop (G : List I → List I → M) (w : List I) :
    ∑ p ∈ Finset.range w.length, G (w.take p) (w.drop p) =
      cuts (fun x j y => G x (j :: y)) w := by
  induction w generalizing G with
  | nil => rfl
  | cons i w ih =>
    rw [List.length_cons, Finset.sum_range_succ', cuts_cons, ← ih fun x => G (i :: x), add_comm]
    rfl

variable (odd : I → Bool)

/-- The rotations of a word begin with each of its letters once. -/
theorem around_cuts (g : List I → M) (w : List I) : around odd g w =
    cuts (fun x j y => (-1 : ℂ) ^ (deg odd x * deg odd (j :: y)) • g (j :: y ++ x)) w := by
  rw [around_apply]
  exact sum_take_drop (fun x y => (-1 : ℂ) ^ (deg odd x * deg odd y) • g (y ++ x)) w

theorem around_congr {g g' : List I → M} {w : List I}
    (h : ∀ i u, deg odd (i :: u) = deg odd w → g (i :: u) = g' (i :: u)) :
    around odd g w = around odd g' w := by
  rw [around_cuts, around_cuts]
  refine cuts_congr fun x j y hw => ?_
  rw [List.cons_append, h]
  rw [hw]
  simp only [deg_cons, deg_append]
  ring

theorem around_congr_length {g g' : List I → M} {w : List I}
    (h : ∀ a, a.length = w.length → g a = g' a) : around odd g w = around odd g' w := by
  rw [around_apply, around_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h _ (by rw [List.length_append, add_comm, ← List.length_append, List.take_append_drop])]

theorem around_comm (G : List I → List I → M) (w w' : List I) :
    around odd (fun a => around odd (G a) w') w =
      around odd (fun b => around odd (fun a => G a b) w) w' := by
  simp only [around_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem around_hom {g : List I → Str odd} {w : List I} {k : ℕ}
    (h : ∀ i u, deg odd (i :: u) = deg odd w → Hom odd k (g (i :: u))) :
    Hom odd k (around odd g w) := by
  intro l
  have e := around_map odd (twist odd l).toLinearMap g w
  rw [AlgHom.toLinearMap_apply] at e
  rw [← e, ← around_smul]
  exact around_congr odd fun i u hu => h i u hu l

theorem cuts_hom {F : List I → I → List I → Str odd} {w : List I} {k : ℕ}
    (h : ∀ x j y, w = x ++ j :: y → Hom odd k (F x j y)) : Hom odd k (cuts F w) := by
  intro l
  have e := cuts_map (twist odd l).toLinearMap F w
  rw [AlgHom.toLinearMap_apply] at e
  rw [e, ← cuts_smul]
  exact cuts_congr fun x j y hw => h x j y hw l

/-! ## The two operations on words -/

/-- A symmetric matrix which pairs letters of different parities. -/
structure Kernel where
  /-- The entries of the matrix. -/
  val : I → I → ℂ
  symm : ∀ i j, val i j = val j i
  parity : ∀ i j, val i j ≠ 0 → par odd i + par odd j = 1

variable {odd} (κ : Kernel odd)

section Formulas

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Remove the first letter `a^i` of a word and another letter `a^j`, with the factor `κ i j` and
the sign of the letters between them. The result is the product of the values of the function `Φ` on
the two words that remain on the two sides of `a^j`. -/
def splitFirst (Φ : List I → A) : List I → A
  | [] => 0
  | i :: u => cuts (fun x j y => (κ.val i j * (-1) ^ (par odd j * deg odd x)) • (Φ x * Φ y)) u

/-- Remove two letters of a cyclic word. The two arcs between them become words. The factor `1/2`
appears because every pair of letters is counted twice. -/
def split (Φ : List I → A) (w : List I) : A := (2 : ℂ)⁻¹ • around odd (splitFirst κ Φ) w

/-- Remove the first letters `a^i` and `a^j` of two words, with the factor `κ i j`, and join what
remains. The result is the value of `Φ` on this word. -/
def joinFirst (Φ : List I → M) : List I → List I → M
  | i :: u, j :: v => (κ.val i j * (-1) ^ (par odd j * deg odd u)) • Φ (u ++ v)
  | [], _ => 0
  | _ :: _, [] => 0

/-- Remove a letter from each of two cyclic words and join what remains to one word. -/
def join (Φ : List I → M) (w w' : List I) : M :=
  around odd (fun a => around odd (joinFirst κ Φ a) w') w

theorem splitFirst_congr {Φ Ψ : List I → A} {a : List I} (c : ℂ)
    (h : ∀ x y, x.length + y.length + 2 = a.length → Φ x * Φ y = c • (Ψ x * Ψ y)) :
    splitFirst κ Φ a = c • splitFirst κ Ψ a := by
  match a with
  | [] => rw [splitFirst, splitFirst, smul_zero]
  | i :: u =>
    rw [splitFirst, splitFirst, ← cuts_smul]
    refine cuts_congr fun x j y hu => ?_
    rw [h x y (by rw [hu]; simp only [List.length_cons, List.length_append]; omega), smul_comm]

theorem split_map {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (Φ : List I → A)
    (w : List I) : f (split κ Φ w) = split κ (f ∘ Φ) w := by
  have h := around_map odd f.toLinearMap (splitFirst κ Φ) w
  rw [AlgHom.toLinearMap_apply] at h
  rw [split, map_smul, ← h, split]
  refine congrArg (fun g => (2 : ℂ)⁻¹ • around odd g w) (funext fun a => ?_)
  match a with
  | [] => exact map_zero f
  | i :: u =>
    refine (cuts_map f.toLinearMap _ u).trans (cuts_congr fun x j y _ => ?_)
    rw [AlgHom.toLinearMap_apply, map_smul, map_mul]
    rfl

theorem split_smul (c : ℂ) (Φ : List I → A) (w : List I) :
    split κ (c • Φ) w = (c * c) • split κ Φ w := by
  have h : splitFirst κ (c • Φ) = (c * c) • splitFirst κ Φ := funext fun a =>
    splitFirst_congr κ (c * c) fun x y _ => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_mul_smul_comm]
  rw [split, h, around_smul, smul_comm, ← split]

theorem join_map (f : M →ₗ[ℂ] N) (Φ : List I → M) (w w' : List I) :
    f (join κ Φ w w') = join κ (f ∘ Φ) w w' := by
  rw [join, ← around_map, join]
  refine congrArg (around odd · w) (funext fun a => ?_)
  rw [Function.comp_apply, ← around_map]
  refine congrArg (around odd · w') (funext fun b => ?_)
  match a, b with
  | [], _ => exact map_zero f
  | _ :: _, [] => exact map_zero f
  | i :: u, j :: v => exact map_smul f _ _

theorem join_smul (c : ℂ) (Φ : List I → M) (w w' : List I) :
    join κ (c • Φ) w w' = c • join κ Φ w w' := by
  have h := join_map κ (c • (LinearMap.id : M →ₗ[ℂ] M)) Φ w w'
  rw [LinearMap.smul_apply, LinearMap.id_apply] at h
  rw [h]
  exact congrArg (join κ · w w') (funext fun _ => rfl)

end Formulas

theorem splitFirst_hom (i : I) (u : List I) :
    Hom odd (deg odd (i :: u) + 1) (splitFirst κ (word odd) (i :: u)) := by
  refine cuts_hom odd fun x j y hu => ?_
  by_cases h : κ.val i j = 0
  · rw [h, zero_mul, zero_smul]; exact .zero
  · refine .smul _ (((Hom.word x).mul (Hom.word y)).congr ?_)
    have hp := κ.parity i j h
    rw [hu]
    simp only [deg_cons, deg_append]
    exact ⟨deg odd x + deg odd y + 1, by omega⟩

theorem split_hom (w : List I) : Hom odd (deg odd w + 1) (split κ (word odd) w) :=
  .smul _ (around_hom odd fun i u hu => hu ▸ splitFirst_hom κ i u)

theorem split_cyclic : IsCyclic odd (split κ (word odd)) := (around_cyclic odd _).smul _

theorem joinFirst_hom (a b : List I) :
    Hom odd (deg odd b + (deg odd a + 1)) (joinFirst κ (word odd) a b) := by
  match a, b with
  | [], b => exact .zero
  | i :: u, [] => exact .zero
  | i :: u, j :: v =>
    by_cases h : κ.val i j = 0
    · rw [joinFirst, h, zero_mul, zero_smul]; exact .zero
    · refine .smul _ ((Hom.word (u ++ v)).congr ?_)
      have hp := κ.parity i j h
      simp only [deg_cons, deg_append]
      exact ⟨deg odd u + deg odd v + 1, by omega⟩

theorem join_hom (w w' : List I) :
    Hom odd (deg odd w' + (deg odd w + 1)) (join κ (word odd) w w') :=
  around_hom odd fun i u hu => around_hom odd fun j v hv => by
    rw [← hu, ← hv]; exact joinFirst_hom κ _ _

theorem join_cyclic_left (w' : List I) : IsCyclic odd fun w => join κ (word odd) w w' :=
  around_cyclic odd _

theorem join_cyclic (w : List I) : IsCyclic odd (join κ (word odd) w) := by
  have h : join κ (word odd) w =
      around odd fun b => around odd (fun a => joinFirst κ (word odd) a b) w :=
    funext fun w' => around_comm odd _ _ _
  rw [h]
  exact around_cyclic odd _

theorem joinFirst_symm (a b : List I) :
    joinFirst κ (word odd) a b =
      (-1 : ℂ) ^ (deg odd a * deg odd b) • joinFirst κ (word odd) b a := by
  match a, b with
  | [], [] => simp [joinFirst]
  | [], _ :: _ => simp [joinFirst]
  | _ :: _, [] => simp [joinFirst]
  | i :: u, j :: v =>
    rw [joinFirst, joinFirst, κ.symm j i, (word_cyclic odd).append v u, smul_smul, smul_smul]
    by_cases h : κ.val i j = 0
    · rw [h]; simp
    · have hp := κ.parity i j h
      congr 1
      have e : (-1 : ℂ) ^ (deg odd (i :: u) * deg odd (j :: v)) *
          ((-1) ^ (par odd i * deg odd v) * (-1) ^ (deg odd v * deg odd u)) =
          (-1) ^ (par odd j * deg odd u) := by
        rw [← pow_add, ← pow_add]
        refine sign_congr ?_
        simp only [deg_cons]
        have hq : par odd i * par odd j = 0 := by
          rcases Nat.eq_zero_or_pos (par odd i) with h0 | h0
          · rw [h0, zero_mul]
          · rw [show par odd j = 0 by omega, mul_zero]
        refine ⟨par odd i * deg odd v + deg odd u * par odd j + deg odd u * deg odd v, ?_⟩
        linear_combination hq
      rw [← e]
      ring

theorem join_symm (w w' : List I) :
    join κ (word odd) w w' = (-1 : ℂ) ^ (deg odd w * deg odd w') • join κ (word odd) w' w := by
  rw [join, join, around_comm odd _ w' w, ← around_smul]
  refine around_congr odd fun i u hu => ?_
  rw [Pi.smul_apply, ← around_smul]
  refine around_congr odd fun j v hv => ?_
  rw [Pi.smul_apply, joinFirst_symm, hu, hv]

/-! ## The operators -/

/-- **The operator `V` of `SPEC.md`**, the derivation which splits a word in two. -/
def splitting : Str odd →ₗ[ℂ] Str odd := deriv 1 (split κ (word odd)) (split_hom κ) (split_cyclic κ)

theorem splitting_word (w : List I) : splitting κ (word odd w) = split κ (word odd) w :=
  deriv_word _ _ _ _ _

/-- `V` is a derivation. -/
theorem splitting_mul (x y : Str odd) :
    splitting κ (x * y) = splitting κ x * y + twist odd 1 x * splitting κ y := deriv_mul _ _ _ _ _ _

/-- The derivation which removes a letter from the word `w` and one from another word and joins what
remains. -/
def joinWord (w : List I) : Str odd →ₗ[ℂ] Str odd :=
  deriv (deg odd w + 1) (join κ (word odd) w) (join_hom κ w) (join_cyclic κ w)

theorem joinWord_word (w w' : List I) : joinWord κ w (word odd w') = join κ (word odd) w w' :=
  deriv_word _ _ _ _ _

theorem joinWord_cons (w w' : List I) (x : Str odd) : joinWord κ w (word odd w' * x) =
    join κ (word odd) w w' * x +
      (-1 : ℂ) ^ ((deg odd w + 1) * deg odd w') • (word odd w' * joinWord κ w x) :=
  deriv_cons _ _ _ _ _ _

theorem joinWord_scalar (w : List I) (z : ℂ) : joinWord κ w (algebraMap ℂ _ z) = 0 :=
  deriv_scalar _ _ _ _ _

theorem joinWord_cyclic : IsCyclic odd (joinWord κ) := by
  refine isCyclic_iff.mpr fun i u => LinearMap.ext fun x => ?_
  have d : deg odd (i :: u) = deg odd (u ++ [i]) := by simp [add_comm]
  induction x using str_induction with
  | scalar z => rw [LinearMap.smul_apply, joinWord_scalar, joinWord_scalar, smul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | cons w x ih =>
    have e : join κ (word odd) (i :: u) w =
        (-1 : ℂ) ^ (par odd i * deg odd u) • join κ (word odd) (u ++ [i]) w :=
      isCyclic_iff.mp (join_cyclic_left κ w) i u
    rw [LinearMap.smul_apply] at ih ⊢
    rw [joinWord_cons, joinWord_cons, ih, e, d]
    simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_comm ((-1 : ℂ) ^ (par odd i * _))]

/-- **The operator `Δ` of `SPEC.md`**, which joins two words. -/
def joining : Str odd →ₗ[ℂ] Str odd :=
  recursion odd 1 (joinWord κ) (fun u v x => by
    rw [joinWord_cons, joinWord_cons, join_symm κ u v]
    simp only [smul_add, smul_smul, smul_mul_assoc, ← pow_add, add_assoc]
    rw [add_comm (_ • (word odd v * _))]
    congr 3
    · refine sign_congr ⟨deg odd u + deg odd u * deg odd v, by ring⟩
    · congr 1
      ring) (joinWord_cyclic κ)

theorem joining_scalar (z : ℂ) : joining κ (algebraMap ℂ _ z) = 0 := recursion_scalar _ _ _ _ _ _

theorem joining_cons (w : List I) (x : Str odd) : joining κ (word odd w * x) =
    joinWord κ w x + (-1 : ℂ) ^ deg odd w • (word odd w * joining κ x) := by
  rw [joining, recursion_mul, one_mul]

/-- `Δ` is zero on a single word. -/
theorem joining_word (w : List I) : joining κ (word odd w) = 0 := by
  have h := joinWord_scalar κ w 1
  rw [map_one] at h
  exact (recursion_word _ _ _ _ _ _).trans h

/-- The failure of `Δ` to be a derivation. -/
def bracket (x y : Str odd) : Str odd :=
  joining κ (x * y) - joining κ x * y - twist odd 1 x * joining κ y

theorem joining_mul (x y : Str odd) : joining κ (x * y) =
    joining κ x * y + twist odd 1 x * joining κ y + bracket κ x y := by
  rw [bracket]
  abel

theorem bracket_smul (c : ℂ) (x y : Str odd) : bracket κ (c • x) y = c • bracket κ x y := by
  simp only [bracket, smul_mul_assoc, map_smul, smul_sub]

theorem bracket_word (w : List I) (y : Str odd) : bracket κ (word odd w) y = joinWord κ w y := by
  rw [bracket, joining_cons, joining_word, twist_word, zero_mul, sub_zero, smul_mul_assoc, one_mul,
    add_sub_cancel_right]

/-- **`Δ` joins two words.** -/
theorem joining_words (w w' : List I) :
    joining κ (word odd w * word odd w') = join κ (word odd) w w' := by
  rw [joining_cons, joining_word, mul_zero, smul_zero, add_zero, joinWord_word]

theorem bracket_cons (w : List I) (x y : Str odd) : bracket κ (word odd w * x) y =
    (-1 : ℂ) ^ deg odd w • (word odd w * bracket κ x y) +
      twist odd (deg odd w + 1) x * joinWord κ w y := by
  rw [bracket, mul_assoc, joining_cons, joining_cons, joinWord, deriv_mul, ← joinWord, joining_mul,
    map_mul, twist_word, one_mul]
  simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_assoc]
  abel

theorem bracket_scalar (z : ℂ) (y : Str odd) : bracket κ (algebraMap ℂ _ z) y = 0 := by
  rw [bracket, joining_scalar, AlgHom.commutes, ← Algebra.smul_def, ← Algebra.smul_def, map_smul,
    zero_mul, sub_zero, sub_self]

theorem bracket_add (x x' y : Str odd) : bracket κ (x + x') y = bracket κ x y + bracket κ x' y := by
  simp only [bracket, add_mul, map_add]
  abel

theorem bracket_sum {α : Type*} (x : Str odd) (s : Finset α) (y : α → Str odd) :
    bracket κ x (∑ i ∈ s, y i) = ∑ i ∈ s, bracket κ x (y i) := by
  simp only [bracket, Finset.mul_sum, map_sum, Finset.sum_sub_distrib]

/-- **`Δ` is an operator of second order**: `bracket κ x` is a derivation. The sign is the one for
an element `y` of parity `l` which passes `x` and the odd bracket. -/
theorem bracket_mul (x : Str odd) {l : ℕ} {y : Str odd} (hy : Hom odd l y) (z : Str odd) :
    bracket κ x (y * z) =
      bracket κ x y * z + (-1 : ℂ) ^ l • (y * bracket κ (twist odd l x) z) := by
  induction x using str_induction with
  | scalar c =>
    rw [AlgHom.commutes]
    simp only [bracket_scalar, zero_mul, mul_zero, smul_zero, add_zero]
  | add x x' hx hx' =>
    rw [bracket_add, hx, hx', map_add, bracket_add, bracket_add, add_mul, mul_add, smul_add]
    abel
  | cons w x ih =>
    have h₁ : word odd w * y = (-1 : ℂ) ^ (deg odd w * l) • (y * word odd w) := by
      rw [hy.mul_word w, smul_smul, negOne_sq, one_smul]
    have h₂ : twist odd (deg odd w + 1) x * y =
        y * twist odd (deg odd w + 1) (twist odd l x) := by
      rw [hy.move, twist_comm]
    have h₃ : joinWord κ w (y * z) = joinWord κ w y * z +
        (-1 : ℂ) ^ ((deg odd w + 1) * l) • (y * joinWord κ w z) := by
      rw [joinWord, deriv_mul, hy, smul_mul_assoc]
    rw [bracket_cons, ih, h₃, bracket_cons, map_mul, twist_word, smul_mul_assoc, bracket_smul,
      bracket_cons]
    simp only [mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, ← mul_assoc, h₁, h₂,
      smul_smul]
    rw [add_add_add_comm]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_)) <;>
      ring

end HTProof.Strings
end
