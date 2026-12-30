module

public import HTProof.Point.Wick
public import HTProof.Strings.Operator
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The values of cyclic words on matrices

For section 8 of `SPEC.md`. For a finite index set `n` the polynomials in the entries
of the matrices `a^i` are `Entries odd n`, where the entries of `a^i` have the parity of the letter
`i`. The value of the variable of the word `w` is `ħ tr w(a)` (`value`). For the empty word it is
`ħ n`.

The operator `(ħ/2) ∑ κ i j tr(∂_{a^i} ∂_{a^j})` is `ħ • contract (entryKernel κ)`. On the values it
is `V + ħ² Δ`, for every size of the matrices (`value_operator`). Here `V = splitting κ` splits a
word in two and `Δ = joining κ` joins two words.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Point (Poly var par pd contract)
open Pairing.Operator (Homogeneous homogeneous_commute twist_homogeneous)
open scoped Classical

/-! ## Products of matrices along a word -/

section Product

variable {I n : Type} [Fintype n] {A : Type*} [Semiring A] (a : I → Matrix n n A)

/-- The product of the matrices of the letters of a word. -/
def product (w : List I) : Matrix n n A := (w.map a).prod

@[simp] theorem product_nil : product a [] = 1 := rfl

theorem product_cons (i : I) (w : List I) : product a (i :: w) = a i * product a w := by
  simp [product]

theorem product_append (u v : List I) : product a (u ++ v) = product a u * product a v := by
  simp [product]

end Product

/-! ## Contractions with an odd kernel -/

section Contract

variable {ι : Type} [Fintype ι] {o : ι → Bool} {K : ι → ι → ℂ}

/-- The contraction of a variable of `x` with a variable of `y`. -/
def pairing (o : ι → Bool) (K : ι → ι → ℂ) (x y : Poly o) : Poly o :=
  ∑ i, ∑ j, K i j • (Pairing.Operator.twist o (par o j) (pd o i x) * pd o j y)

omit [Fintype ι] in
theorem twist_pd_pair {i j : ι} (h : par o i + par o j = 1) (x : Poly o) :
    pd o j (Pairing.Operator.twist o (par o i) x) =
      Pairing.Operator.twist o (par o i) (pd o j x) := by
  have h' : par o i * par o j = 0 := by
    rcases Nat.eq_zero_or_pos (par o i) with h0 | h0
    · rw [h0, zero_mul]
    · rw [show par o j = 0 by omega, mul_zero]
  rw [Point.twist_pd, h', pow_zero, one_smul]

/-- The contraction with a symmetric kernel which pairs variables of different parities is an
operator of second order. -/
theorem contract_mul (hs : ∀ i j, K i j = K j i) (hK : ∀ i j, K i j ≠ 0 → par o i + par o j = 1)
    (x y : Poly o) : contract o K (x * y) = contract o K x * y +
      Pairing.Operator.twist o 1 x * contract o K y + pairing o K x y := by
  have h (i j : ι) : K i j • pd o j (pd o i (x * y)) =
      K i j • pd o j (pd o i x) * y + Pairing.Operator.twist o 1 x * K i j • pd o j (pd o i y) +
        (K i j • (Pairing.Operator.twist o (par o j) (pd o i x) * pd o j y) +
          K j i • (Pairing.Operator.twist o (par o i) (pd o j x) * pd o i y)) := by
    by_cases hij : K i j = 0
    · rw [← hs i j, hij]; simp
    · have hp := hK i j hij
      rw [← hs i j, Point.pd_mul, map_add, Point.pd_mul, Point.pd_mul, Point.twist_twist,
        add_comm (par o j), hp, twist_pd_pair hp]
      simp only [smul_add, smul_mul_assoc, mul_smul_comm]
      abel
  have e : ∑ i, ∑ j, K j i • (Pairing.Operator.twist o (par o i) (pd o j x) * pd o i y) =
      pairing o K x y := Finset.sum_comm
  rw [Point.contract_apply, Point.contract_apply, Point.contract_apply]
  simp only [h, Finset.sum_add_distrib]
  rw [e, ← pairing]
  simp only [smul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  module

/-- The contraction with such a kernel squares to zero. -/
theorem contract_sq (hK : ∀ i j, K i j ≠ 0 → par o i + par o j = 1) (x : Poly o) :
    contract o K (contract o K x) = 0 := by
  have h (i j k l : ι) (y : Poly o) (h₁ : par o i + par o j = 1) (h₂ : par o k + par o l = 1) :
      pd o l (pd o k (pd o j (pd o i y))) = -pd o j (pd o i (pd o l (pd o k y))) := by
    rw [Point.pd_comm o k j, Point.pd_comm o k i]
    simp only [map_smul]
    rw [Point.pd_comm o l j, Point.pd_comm o l i]
    simp only [map_smul, smul_smul, ← pow_add]
    rw [← neg_one_smul ℂ (pd o j _)]
    congr 1
    rw [show par o k * par o j + (par o k * par o i + (par o l * par o j + par o l * par o i)) =
      (par o k + par o l) * (par o i + par o j) by ring, h₁, h₂]
    norm_num
  rw [Point.contract_apply, Point.contract_apply]
  simp only [map_smul, map_sum, Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  simp only [← Fintype.sum_prod_type' (f := fun i j => (2 : ℂ)⁻¹ • _ • (2 : ℂ)⁻¹ • K i j • _)]
  refine Point.sum_antisymm (κ := ι × ι) _ fun a b => ?_
  by_cases ha : K a.1 a.2 = 0
  · simp [ha]
  by_cases hb : K b.1 b.2 = 0
  · simp [hb]
  rw [h _ _ _ _ _ (hK _ _ hb) (hK _ _ ha)]
  simp only [smul_neg, smul_smul]
  congr 2
  ring

end Contract

/-! ## The polynomials in the entries -/

variable {I : Type} (odd : I → Bool) (n : Type)

/-- The entries of the matrix `a^i` have the parity of the letter `i`. -/
abbrev entryOdd : I × n × n → Bool := fun e => odd e.1

/-- The polynomials in the entries of the matrices `a^i`. -/
abbrev Entries := Poly (entryOdd odd n)

variable [Fintype n]

/-- The matrices `a^i` of the variables. -/
def letters (i : I) : Matrix n n (Entries odd n) := .of fun p q => var _ (i, p, q)

variable {n} in
theorem product_hom (w : List I) (p q : n) :
    Homogeneous (entryOdd odd n) (deg odd w) (product (letters odd n) w p q) := by
  induction w generalizing p with
  | nil =>
    rw [product_nil, Matrix.one_apply]
    split
    · exact Point.homogeneous_one _
    · exact .zero
  | cons i w ih =>
    rw [product_cons, Matrix.mul_apply, deg_cons]
    exact .sum _ fun r _ => (Point.homogeneous_var (entryOdd odd n) (i, p, r)).mul (ih r)

/-- The trace of the product of the matrices along a word. -/
def trace (w : List I) : Entries odd n := (product (letters odd n) w).trace

theorem trace_hom (w : List I) : Homogeneous (entryOdd odd n) (deg odd w) (trace odd n w) :=
  .sum _ fun p _ => product_hom odd w p p

/-- The trace is a function of cyclic words. -/
theorem trace_cyclic : IsCyclic odd (trace odd n) := by
  refine isCyclic_iff.mpr fun i u => ?_
  have h (p q : n) : letters odd n i p q * product (letters odd n) u q p =
      (-1 : ℂ) ^ (par odd i * deg odd u) • (product (letters odd n) u q p * letters odd n i p q) :=
    homogeneous_commute (Point.homogeneous_var (entryOdd odd n) (i, p, q)) (product_hom odd u q p)
  have e : product (letters odd n) [i] = letters odd n i := by simp [product_cons]
  simp only [trace, product_append, product_cons, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, h, e, Finset.smul_sum]
  exact Finset.sum_comm

variable (ħ : ℂ)

/-- **The value of a polynomial in cyclic words for matrices of size `n`.** The value of the word
`w` is `ħ tr w(a)`. -/
def value : Str odd →ₐ[ℂ] Entries odd n :=
  lift odd (fun w => ħ • trace odd n w)
    (fun u v => by
      rw [smul_mul_smul_comm, homogeneous_commute (trace_hom odd n u) (trace_hom odd n v),
        smul_mul_smul_comm, smul_comm])
    ((trace_cyclic odd n).smul ħ)

@[simp] theorem value_word (w : List I) : value odd n ħ (word odd w) = ħ • trace odd n w :=
  lift_word _ _ _ _ _

/-- The value of the empty word is `ħ n`. -/
theorem value_empty : value odd n ħ (word odd []) =
    algebraMap ℂ _ (ħ * Fintype.card n) := by
  rw [value_word, trace, product_nil, Matrix.trace_one, Algebra.algebraMap_eq_smul_one, mul_smul,
    ← Algebra.algebraMap_eq_smul_one, map_natCast]

/-! ## Derivatives of traces -/

variable {n ħ}

/-- The derivative of an entry of a product: one letter is removed. -/
theorem pd_product (e : I × n × n) (w : List I) (r s : n) :
    pd (entryOdd odd n) e (product (letters odd n) w r s) =
      cuts (fun x j y => if j = e.1 then (-1 : ℂ) ^ (par odd j * deg odd x) •
        (product (letters odd n) x r e.2.1 * product (letters odd n) y e.2.2 s) else 0) w := by
  induction w generalizing r with
  | nil =>
    rw [product_nil, Matrix.one_apply, cuts_nil]
    split
    · exact Point.pd_one _ _
    · exact map_zero _
  | cons i w ih =>
    have h (t : n) : pd (entryOdd odd n) e (letters odd n i r t * product (letters odd n) w t s) =
        (if (i, r, t) = e then product (letters odd n) w t s else 0) +
          cuts (fun x j y => if j = e.1 then (-1 : ℂ) ^ (par odd j * deg odd (i :: x)) •
            (letters odd n i r t * product (letters odd n) x t e.2.1 *
              product (letters odd n) y e.2.2 s) else 0) w := by
      refine (Point.pd_cons (entryOdd odd n) e (i, r, t) _).trans
        (congrArg₂ (· + ·) (by congr) ?_)
      rw [ih]
      refine (cuts_map ((-1 : ℂ) ^ (par odd e.1 * par odd i) •
        LinearMap.mulLeft ℂ (letters odd n i r t)) _ w).trans (cuts_congr fun x j y _ => ?_)
      simp only [LinearMap.smul_apply, LinearMap.mulLeft_apply]
      split
      · rename_i hj
        rw [hj, mul_smul_comm, smul_smul, ← pow_add, mul_assoc, deg_cons, mul_add]
      · rw [mul_zero, smul_zero]
    rw [product_cons, Matrix.mul_apply, map_sum]
    simp only [h, Finset.sum_add_distrib]
    rw [cuts_cons, ← cuts_sum]
    congr 1
    · obtain ⟨i', p, q⟩ := e
      by_cases hi : i = i' <;> by_cases hr : r = p <;>
        simp [hi, hr, Prod.ext_iff]
    · refine cuts_congr fun x j y _ => ?_
      split
      · rw [product_cons, Matrix.mul_apply, Finset.sum_mul, Finset.smul_sum]
      · exact Finset.sum_const_zero

/-- Remove the first letter of a word if it is the one of the entry `e`, and take the entry of the
remaining product which closes the trace. -/
def openAt (e : I × n × n) : List I → Entries odd n
  | [] => 0
  | i :: u => if i = e.1 then product (letters odd n) u e.2.2 e.2.1 else 0

/-- The derivative of a trace. -/
theorem pd_trace (e : I × n × n) (w : List I) :
    pd (entryOdd odd n) e (trace odd n w) = around odd (openAt odd e) w := by
  rw [trace, Matrix.trace, map_sum]
  simp only [Matrix.diag_apply, pd_product]
  rw [← cuts_sum, around_cuts]
  refine cuts_congr fun x j y _ => ?_
  rw [List.cons_append, openAt]
  split
  · rename_i hj
    have h (r : n) : product (letters odd n) x r e.2.1 * product (letters odd n) y e.2.2 r =
        (-1 : ℂ) ^ (deg odd x * deg odd y) •
          (product (letters odd n) y e.2.2 r * product (letters odd n) x r e.2.1) :=
      homogeneous_commute (product_hom odd x _ _) (product_hom odd y _ _)
    simp only [h, smul_smul, ← pow_add]
    rw [← Finset.smul_sum, ← Matrix.mul_apply, ← product_append, deg_cons]
    congr 2
    ring
  · rw [smul_zero]
    exact Finset.sum_const_zero

/-! ## The operator on the matrices -/

variable [Fintype I] {odd} (κ : Kernel odd)

/-- The kernel of the operator `∑ κ i j tr(∂_{a^i} ∂_{a^j})`. -/
def entryKernel (n : Type) (e f : I × n × n) : ℂ :=
  if e.2.1 = f.2.2 ∧ e.2.2 = f.2.1 then κ.val e.1 f.1 else 0

omit [Fintype n] [Fintype I] in
theorem entryKernel_symm (e f : I × n × n) : entryKernel κ n e f = entryKernel κ n f e := by
  simp only [entryKernel, κ.symm e.1 f.1, eq_comm (a := e.2.1), eq_comm (a := e.2.2), and_comm]

omit [Fintype n] [Fintype I] in
theorem entryKernel_parity (e f : I × n × n) (h : entryKernel κ n e f ≠ 0) :
    par (entryOdd odd n) e + par (entryOdd odd n) f = 1 := by
  rw [entryKernel] at h
  split at h
  · exact κ.parity _ _ h
  · exact absurd rfl h

/-- The entries are contracted as in the trace of a product of two matrices. -/
theorem sum_entryKernel {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : I × n × n → I × n × n → M) : ∑ e, ∑ f, entryKernel κ n e f • F e f =
      ∑ i, ∑ j, κ.val i j • ∑ p, ∑ q, F (i, p, q) (j, q, p) := by
  have h (i : I) (p q : n) : ∑ f, entryKernel κ n (i, p, q) f • F (i, p, q) f =
      ∑ j, κ.val i j • F (i, p, q) (j, q, p) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q, Finset.sum_eq_single p]
    · simp [entryKernel]
    · intro r _ hr
      simp [entryKernel, Ne.symm hr]
    · simp
    · intro r _ hr
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [entryKernel, Ne.symm hr]
    · simp
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [h, Finset.smul_sum]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]

/-- The contraction with this kernel is `(1/2) ∑ κ i j tr(∂_{a^i} ∂_{a^j})`. -/
theorem contract_entries (x : Entries odd n) : contract (entryOdd odd n) (entryKernel κ n) x =
    (2 : ℂ)⁻¹ • ∑ i, ∑ j, κ.val i j • ∑ p, ∑ q,
      pd (entryOdd odd n) (i, p, q) (pd (entryOdd odd n) (j, q, p) x) := by
  rw [Point.contract_apply, sum_entryKernel, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [κ.symm, Finset.sum_comm]

/-- **A contraction in one trace splits it in two.** -/
theorem contract_trace (w : List I) :
    contract (entryOdd odd n) (entryKernel κ n) (trace odd n w) = split κ (trace odd n) w := by
  have h (e f : I × n × n) : entryKernel κ n e f •
      pd (entryOdd odd n) f (pd (entryOdd odd n) e (trace odd n w)) =
        around odd (fun a => entryKernel κ n e f • pd (entryOdd odd n) f (openAt odd e a)) w := by
    rw [pd_trace, ← around_map, ← around_smul]
    rfl
  rw [Point.contract_apply, split]
  simp only [h]
  simp only [← around_sum]
  refine congrArg (fun g => (2 : ℂ)⁻¹ • around odd g w) (funext fun a => ?_)
  match a with
  | [] => simp [openAt, splitFirst]
  | i :: u =>
    rw [sum_entryKernel, Finset.sum_eq_single i, splitFirst]
    · have hc (j : I) (p q : n) : pd (entryOdd odd n) (j, q, p) (openAt odd (i, p, q) (i :: u)) =
          cuts (fun x j' y => if j' = j then (-1 : ℂ) ^ (par odd j' * deg odd x) •
            (product (letters odd n) x q q * product (letters odd n) y p p) else 0) u := by
        rw [openAt, ite_eq_left rfl, pd_product]
      simp only [hc, ← cuts_sum, ← cuts_smul]
      refine cuts_congr fun x j y _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [ite_true, ← Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        rfl
      · intro j' _ hj
        simp [Ne.symm hj]
      · simp
    · intro i' _ hi
      simp [openAt, Ne.symm hi]
    · simp

/-- **A contraction between two traces joins them.** -/
theorem pairing_trace (w w' : List I) :
    pairing (entryOdd odd n) (entryKernel κ n) (trace odd n w) (trace odd n w') =
      join κ (trace odd n) w w' := by
  have hm (g h : List I → Entries odd n) : around odd g w * around odd h w' =
      around odd (fun a => around odd (fun b => g a * h b) w') w := by
    have h₁ (a : List I) : around odd (fun b => g a * h b) w' = g a * around odd h w' :=
      around_map odd (LinearMap.mulLeft ℂ (g a)) h w'
    simp only [h₁]
    exact (around_map odd (LinearMap.mulRight ℂ (around odd h w')) g w).symm
  have h (e f : I × n × n) : entryKernel κ n e f • (Pairing.Operator.twist (entryOdd odd n)
      (par (entryOdd odd n) f) (pd (entryOdd odd n) e (trace odd n w)) *
        pd (entryOdd odd n) f (trace odd n w')) =
      around odd (fun a => around odd (fun b => entryKernel κ n e f •
        (Pairing.Operator.twist (entryOdd odd n) (par (entryOdd odd n) f) (openAt odd e a) *
          openAt odd f b)) w') w := by
    have h₁ : Pairing.Operator.twist (entryOdd odd n) (par (entryOdd odd n) f)
        (around odd (openAt odd e) w) = around odd (fun a =>
          Pairing.Operator.twist (entryOdd odd n) (par (entryOdd odd n) f) (openAt odd e a)) w :=
      (around_map odd (Pairing.Operator.twist (entryOdd odd n)
        (par (entryOdd odd n) f)).toLinearMap _ w).symm
    rw [pd_trace, pd_trace, h₁, hm, ← around_smul]
    exact congrArg (around odd · w) (funext fun a => (around_smul odd _ _ w').symm)
  rw [pairing, join]
  simp only [h]
  simp only [← around_sum]
  refine congrArg (around odd · w) (funext fun a => congrArg (around odd · w') (funext fun b => ?_))
  match a, b with
  | [], _ => simp [openAt, joinFirst]
  | _ :: _, [] => simp [openAt, joinFirst]
  | i :: u, j :: v =>
    rw [sum_entryKernel, Finset.sum_eq_single i, Finset.sum_eq_single j, joinFirst]
    · have ht (p q : n) : Pairing.Operator.twist (entryOdd odd n) (par odd j)
          (product (letters odd n) u q p) =
            (-1 : ℂ) ^ (par odd j * deg odd u) • product (letters odd n) u q p :=
        twist_homogeneous _ (product_hom odd u q p)
      simp only [openAt, ite_true]
      change _ • ∑ p, ∑ q, Pairing.Operator.twist (entryOdd odd n) (par odd j)
        (product (letters odd n) u q p) * product (letters odd n) v p q = _
      simp only [ht, smul_mul_assoc, ← Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, trace, product_append]
      rfl
    · intro j' _ hj
      simp [openAt, Ne.symm hj]
    · simp
    · intro i' _ hi
      simp [openAt, Ne.symm hi]
    · simp

/-! ## The values of the two operators -/

variable (ħ : ℂ)

omit [Fintype I] in
theorem value_comp_word : value odd n ħ ∘ word odd = ħ • trace odd n :=
  funext fun w => value_word odd n ħ w

/-- The value of a word split in two is a contraction in its trace. -/
theorem value_split (w : List I) : value odd n ħ (split κ (word odd) w) =
    ħ • contract (entryOdd odd n) (entryKernel κ n) (ħ • trace odd n w) := by
  rw [split_map, value_comp_word, split_smul, map_smul, contract_trace, smul_smul]

/-- The value of two words joined to one is a contraction between their traces. -/
theorem value_join (w w' : List I) : value odd n ħ (join κ (word odd) w w') =
    pairing (entryOdd odd n) (entryKernel κ n) (trace odd n w) (ħ • trace odd n w') := by
  have hs (x y : Entries odd n) : pairing (entryOdd odd n) (entryKernel κ n) x (ħ • y) =
      ħ • pairing (entryOdd odd n) (entryKernel κ n) x y := by
    simp only [pairing, map_smul, mul_smul_comm, Finset.smul_sum, smul_comm ħ]
  rw [hs, pairing_trace, ← join_smul, ← value_comp_word]
  exact join_map κ (value odd n ħ).toLinearMap (word odd) w w'

theorem value_joinWord (w : List I) (y : Str odd) : value odd n ħ (joinWord κ w y) =
    pairing (entryOdd odd n) (entryKernel κ n) (trace odd n w) (value odd n ħ y) := by
  induction y using str_induction with
  | scalar z =>
    rw [joinWord_scalar, map_zero, AlgHom.commutes]
    simp [pairing, Point.pd_scalar]
  | add x y hx hy =>
    simp only [map_add, hx, hy, pairing, mul_add, smul_add, Finset.sum_add_distrib]
  | cons w' y ih =>
    rw [joinWord_cons, map_add, map_mul, value_join, map_smul, map_mul, ih, map_mul, value_word]
    have h (e f : I × n × n) : entryKernel κ n e f • (Pairing.Operator.twist (entryOdd odd n)
        (par (entryOdd odd n) f) (pd (entryOdd odd n) e (trace odd n w)) *
          pd (entryOdd odd n) f (ħ • trace odd n w' * value odd n ħ y)) =
        entryKernel κ n e f • (Pairing.Operator.twist (entryOdd odd n)
          (par (entryOdd odd n) f) (pd (entryOdd odd n) e (trace odd n w)) *
            pd (entryOdd odd n) f (ħ • trace odd n w')) * value odd n ħ y +
        (-1 : ℂ) ^ ((deg odd w + 1) * deg odd w') • (ħ • trace odd n w' *
          entryKernel κ n e f • (Pairing.Operator.twist (entryOdd odd n)
            (par (entryOdd odd n) f) (pd (entryOdd odd n) e (trace odd n w)) *
              pd (entryOdd odd n) f (value odd n ħ y))) := by
      by_cases hk : entryKernel κ n e f = 0
      · simp [hk]
      · have hp := entryKernel_parity κ e f hk
        have h₁ := (trace_hom odd n w').smul ħ
        have h₂ := Point.pd_homogeneous e (trace_hom odd n w)
        have h₃ := homogeneous_commute h₂ (trace_hom odd n w')
        rw [Point.pd_mul_homogeneous f h₁, twist_homogeneous _ h₂]
        simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc, smul_smul] at h₃ ⊢
        rw [h₃]
        simp only [smul_mul_assoc, smul_smul]
        congr 2
        have hq : (-1 : ℂ) ^ (par (entryOdd odd n) f * deg odd w') *
            (-1) ^ ((deg odd w + par (entryOdd odd n) e) * deg odd w') =
              (-1) ^ ((deg odd w + 1) * deg odd w') := by
          rw [← pow_add, ← hp]
          congr 1
          ring
        rw [← hq]
        ring
    simp only [pairing, h, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]

/-- **Polynomials in cyclic words: the operator `(ħ/2) ∑ κ i j tr(∂_{a^i} ∂_{a^j})` on
matrices of any size is `V + ħ² Δ`.** Here `V = splitting κ` splits a word in two and
`Δ = joining κ` joins two words. Neither depends on the size of the matrices or on `ħ`. -/
theorem value_operator (x : Str odd) : value odd n ħ (splitting κ x + ħ ^ 2 • joining κ x) =
    ħ • contract (entryOdd odd n) (entryKernel κ n) (value odd n ħ x) := by
  induction x using str_induction with
  | scalar z =>
    rw [splitting, deriv_scalar, joining_scalar, AlgHom.commutes]
    simp [Point.contract_apply, Point.pd_scalar]
  | add x y hx hy =>
    simp only [map_add, map_smul, smul_add] at hx hy ⊢
    rw [← hx, ← hy]
    abel
  | cons w x ih =>
    have h₁ := contract_mul (entryKernel_symm (n := n) κ) (entryKernel_parity κ) (ħ • trace odd n w)
      (value odd n ħ x)
    have h₂ : pairing (entryOdd odd n) (entryKernel κ n) (ħ • trace odd n w) (value odd n ħ x) =
        ħ • value odd n ħ (joinWord κ w x) := by
      rw [value_joinWord]
      simp only [pairing, map_smul, smul_mul_assoc, Finset.smul_sum, smul_comm ħ]
    have h₃ : Pairing.Operator.twist (entryOdd odd n) 1 (ħ • trace odd n w) =
        (-1 : ℂ) ^ deg odd w • (ħ • trace odd n w) := by
      rw [twist_homogeneous 1 ((trace_hom odd n w).smul ħ), one_mul]
    rw [splitting_mul, splitting_word, joining_cons, twist_word, one_mul]
    simp only [map_add, map_mul, map_smul, value_word, smul_add] at ih h₁ h₂ h₃ ⊢
    rw [h₁, h₂, h₃, value_split]
    simp only [map_smul, smul_add, smul_mul_assoc] at ih ⊢
    have h₄ : trace odd n w * (value odd n ħ (splitting κ x)) +
        trace odd n w * ħ ^ 2 • value odd n ħ (joining κ x) =
          trace odd n w * ħ • contract (entryOdd odd n) (entryKernel κ n) (value odd n ħ x) := by
      rw [← mul_add, ih]
    simp only [mul_smul_comm] at h₄
    linear_combination (norm := module) ((-1 : ℂ) ^ deg odd w * ħ) • h₄

end HTProof.Strings
end
