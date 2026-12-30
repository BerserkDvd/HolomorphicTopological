module

public import HTProof.Strings.Coefficients
public import HTProof.Strings.Genus
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Products of traces along a permutation

For section 8 of `SPEC.md`. Let `π` be a permutation of the numbers `1, ..., r`, and let words `w s`
be given. For matrices of size `n` they define the sum over all indices `p` of the product of the
entries `(p s, p (π s))` of the matrices of the words (`cycleValue`). Up to a sign this is a product
of traces, one for every cycle of `π`.

There is an element `cycleProduct π w` of the algebra of cyclic words, which does not depend on `n`,
with these values, up to a factor `ħ` for every cycle (`value_cycleProduct`). It is a product of one
cyclic word for every cycle, with a sign (`cycleProduct_part`). It is defined by the removal of the
first number.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Equiv (Perm)
open Pairing.Operator (Homogeneous homogeneous_commute)
open scoped Classical

variable {I : Type} (odd : I → Bool)

/-! ## A factor which is moved into a product -/

section Move

variable {ι : Type} {o : ι → Bool}

/-- Move the first factor to the right of the factor with the number `s`. -/
theorem move_into {r a : ℕ} {A : Point.Poly o} (hA : Homogeneous o a A) (f : Fin r → Point.Poly o)
    (b : Fin r → ℕ) (hf : ∀ x, Homogeneous o (b x) (f x)) (s : Fin r) :
    A * (List.ofFn f).prod = (-1 : ℂ) ^ (a * ∑ x with x ≤ s, b x) •
      (List.ofFn (Function.update f s (f s * A))).prod := by
  induction r with
  | zero => exact s.elim0
  | succ r ih =>
    have h₀ : A * f 0 = (-1 : ℂ) ^ (a * b 0) • (f 0 * A) := homogeneous_commute hA (hf 0)
    refine Fin.cases ?_ (fun s => ?_) s
    · have h₁ : ∑ x with x ≤ (0 : Fin (r + 1)), b x = b 0 := by
        rw [Finset.sum_eq_single_of_mem 0 (by simp) fun x hx hne =>
          absurd (Fin.le_zero_iff.mp (Finset.mem_filter.mp hx).2) hne]
      rw [h₁, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc, h₀,
        smul_mul_assoc, Function.update_self]
      simp only [Function.update_of_ne (Fin.succ_ne_zero _)]
    · have h₁ : ∑ x with x ≤ s.succ, b x = b 0 + ∑ x with x ≤ s, b x.succ := by
        rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
        simp [Fin.succ_le_succ_iff]
      have h₂ := ih (fun x => f x.succ) (fun x => b x.succ) (fun x => hf x.succ) s
      rw [h₁, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc, h₀,
        smul_mul_assoc, mul_assoc, h₂, mul_smul_comm, smul_smul, ← pow_add, ← mul_add,
        Function.update_of_ne (Fin.succ_ne_zero s).symm]
      refine congrArg (fun l : Fin r → Point.Poly o => _ • (f 0 * (List.ofFn l).prod)) ?_
      funext x
      by_cases hx : x = s
      · subst hx
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hx, Function.update_of_ne fun h => hx (Fin.succ_injective _ h)]

/-- A sum in one factor. -/
theorem sum_factor {r : ℕ} {α : Type} [Fintype α] (f : Fin r → Point.Poly o) (s : Fin r)
    (g : α → Point.Poly o) : ∑ q, (List.ofFn (Function.update f s (g q))).prod =
      (List.ofFn (Function.update f s (∑ q, g q))).prod := by
  have h := (MultilinearMap.mkPiAlgebraFin ℂ r (Point.Poly o)).map_update_sum Finset.univ s g f
  simp only [MultilinearMap.mkPiAlgebraFin_apply] at h
  exact h.symm

end Move

/-! ## The element for a permutation -/

/-- The number of cycles of a permutation, by removal of the first point. -/
def cycleCount : ∀ {r : ℕ}, Perm (Fin r) → ℕ
  | 0, _ => 0
  | _ + 1, π => Fin.cases (cycleCount (Perm.decomposeFin π).2 + 1)
      (fun _ => cycleCount (Perm.decomposeFin π).2) (Perm.decomposeFin π).1

/-- The product of the cyclic words along the cycles of a permutation, with the sign which arises when
the factors are put in order. If the first point is fixed, its word is a factor. If not, its word is
moved to the end of the word at the preceding point. -/
def cycleProduct : ∀ {r : ℕ}, Perm (Fin r) → (Fin r → List I) → Str odd
  | 0, _, _ => 1
  | _ + 1, π, w => Fin.cases (word odd (w 0) * cycleProduct (Perm.decomposeFin π).2 (Fin.tail w))
      (fun u =>
        let s := (Perm.decomposeFin π).2.symm u
        (-1 : ℂ) ^ (deg odd (w 0) * ∑ x with x ≤ s, deg odd (Fin.tail w x)) •
          cycleProduct (Perm.decomposeFin π).2 (Function.update (Fin.tail w) s (Fin.tail w s ++ w 0)))
      (Perm.decomposeFin π).1

theorem cycleCount_fixed {r : ℕ} (e : Perm (Fin r)) :
    cycleCount (Perm.decomposeFin.symm (0, e)) = cycleCount e + 1 := by
  rw [cycleCount, Equiv.apply_symm_apply]
  rfl

theorem cycleCount_succ {r : ℕ} (u : Fin r) (e : Perm (Fin r)) :
    cycleCount (Perm.decomposeFin.symm (u.succ, e)) = cycleCount e := by
  rw [cycleCount, Equiv.apply_symm_apply]
  rfl

theorem cycleProduct_fixed {r : ℕ} (e : Perm (Fin r)) (w : Fin (r + 1) → List I) :
    cycleProduct odd (Perm.decomposeFin.symm (0, e)) w =
      word odd (w 0) * cycleProduct odd e (Fin.tail w) := by
  rw [cycleProduct, Equiv.apply_symm_apply]
  rfl

theorem cycleProduct_succ {r : ℕ} (u : Fin r) (e : Perm (Fin r)) (w : Fin (r + 1) → List I) :
    cycleProduct odd (Perm.decomposeFin.symm (u.succ, e)) w =
      (-1 : ℂ) ^ (deg odd (w 0) * ∑ x with x ≤ e.symm u, deg odd (Fin.tail w x)) •
        cycleProduct odd e (Function.update (Fin.tail w) (e.symm u) (Fin.tail w (e.symm u) ++ w 0)) := by
  rw [cycleProduct, Equiv.apply_symm_apply]
  rfl

/-- The number of letters if a word is appended to one of the given words. -/
theorem length_update {r : ℕ} (w : Fin r → List I) (s : Fin r) (v : List I) :
    ∑ x, (Function.update w s (w s ++ v) x).length = (∑ x, (w x).length) + v.length := by
  have h (x) : (Function.update w s (w s ++ v) x).length =
      (w x).length + if x = s then v.length else 0 := by
    by_cases hx : x = s
    · subst hx
      rw [Function.update_self, List.length_append, ite_eq_left rfl]
    · rw [Function.update_of_ne hx, ite_eq_right hx, add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The element for a permutation is a combination of products of one word for every cycle. The number
of letters is the sum of the lengths of the given words. -/
theorem cycleProduct_part {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List I) :
    cycleProduct odd π w ∈ part odd (cycleCount π) (∑ s, (w s).length) := by
  induction r with
  | zero => exact one_mem_part
  | succ r ih =>
    obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
    refine Fin.cases ?_ (fun u => ?_) p
    · rw [cycleProduct_fixed, cycleCount_fixed, Fin.sum_univ_succ]
      exact word_mul_part _ (ih e (Fin.tail w))
    · rw [cycleProduct_succ, cycleCount_succ, Fin.sum_univ_succ]
      refine Submodule.smul_mem _ _ ?_
      have h := ih e (Function.update (Fin.tail w) (e.symm u) (Fin.tail w (e.symm u) ++ w 0))
      rw [length_update] at h
      rwa [add_comm]

/-! ## The values -/

section Value

variable {n : Type} [Fintype n]

/-- The sum over the matrix indices of the product of the entries `(p s, p (π s))` of the matrices of
the words. -/
def cycleValue (n : Type) [Fintype n] {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List I) :
    Entries odd n := ∑ p : Fin r → n,
  (List.ofFn fun s => product (letters odd n) (w s) (p s) (p (π s))).prod

/-- **The values for matrices of size `n`.** Every cycle has a factor `ħ`. -/
theorem value_cycleProduct (ħ : ℂ) {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List I) :
    value odd n ħ (cycleProduct odd π w) = ħ ^ cycleCount π • cycleValue odd n π w := by
  induction r with
  | zero =>
    rw [cycleProduct, cycleCount, cycleValue, map_one, pow_zero, one_smul, Fintype.sum_unique]
    simp
  | succ r ih =>
    obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
    refine Fin.cases ?_ (fun u => ?_) p
    · -- the first point is fixed
      have h : cycleValue odd n (Perm.decomposeFin.symm (0, e)) w =
          trace odd n (w 0) * cycleValue odd n e (Fin.tail w) := by
        rw [cycleValue, ← (Fin.consEquiv fun _ => n).sum_comp, Fintype.sum_prod_type, trace,
          Matrix.trace, cycleValue, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
        rw [List.ofFn_succ, List.prod_cons]
        refine congrArg₂ (· * ·) ?_ (congrArg (fun l : Fin r → Entries odd n => (List.ofFn l).prod)
          (funext fun s => ?_))
        · rw [Perm.decomposeFin_symm_apply_zero]
          rfl
        · rw [Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
          rfl
      rw [cycleProduct_fixed, cycleCount_fixed, map_mul, value_word, ih, h, smul_mul_smul_comm, pow_succ']
    · -- the matrix of the first word is moved to the one which precedes it
      let t := e.symm u
      let v := Function.update (Fin.tail w) t (Fin.tail w t ++ w 0)
      let z : ℂ := (-1) ^ (deg odd (w 0) * ∑ x with x ≤ t, deg odd (Fin.tail w x))
      have h : cycleValue odd n (Perm.decomposeFin.symm (u.succ, e)) w =
          z • cycleValue odd n e v := by
        rw [cycleValue, ← (Fin.consEquiv fun _ => n).sum_comp, Fintype.sum_prod_type,
          Finset.sum_comm, cycleValue, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        let f (x : Fin r) : Entries odd n := product (letters odd n) (Fin.tail w x) (p x) (p (e x))
        have hq (q : n) : (List.ofFn fun s => product (letters odd n) (w s)
            ((Fin.consEquiv fun _ => n) (q, p) s) ((Fin.consEquiv fun _ => n) (q, p)
              (Perm.decomposeFin.symm (u.succ, e) s))).prod =
            z • (List.ofFn (Function.update f t (product (letters odd n) (Fin.tail w t) (p t) q *
              product (letters odd n) (w 0) q (p u)))).prod := by
          let g := Function.update f t (product (letters odd n) (Fin.tail w t) (p t) q)
          have hg (x : Fin r) : product (letters odd n) (w x.succ)
              ((Fin.consEquiv fun _ => n) (q, p) x.succ) ((Fin.consEquiv fun _ => n) (q, p)
                (Perm.decomposeFin.symm (u.succ, e) x.succ)) = g x := by
            rw [Perm.decomposeFin_symm_apply_succ]
            by_cases hx : x = t
            · subst hx
              rw [show e t = u from e.apply_symm_apply u, Equiv.swap_apply_right]
              simp only [g, Function.update_self]
              rfl
            · have hu : (e x).succ ≠ u.succ := fun h =>
                hx (e.eq_symm_apply.mpr (Fin.succ_injective _ h))
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hu]
              simp only [g, Function.update_of_ne hx]
              rfl
          have hm := move_into (product_hom odd (w 0) q (p u)) g (fun x => deg odd (Fin.tail w x))
            (fun x => by
              by_cases hx : x = t
              · subst hx
                simp only [g, Function.update_self]
                exact product_hom odd _ _ _
              · simp only [g, Function.update_of_ne hx]
                exact product_hom odd _ _ _) t
          rw [List.ofFn_succ, List.prod_cons, Perm.decomposeFin_symm_apply_zero]
          simp only [hg]
          refine hm.trans ?_
          simp only [g, Function.update_self, Function.update_idem]
          rfl
        simp only [hq]
        rw [← Finset.smul_sum, sum_factor]
        refine congrArg (fun l : Fin r → Entries odd n => z • (List.ofFn l).prod) (funext fun x => ?_)
        by_cases hx : x = t
        · subst hx
          simp only [v, Function.update_self]
          rw [show e t = u from e.apply_symm_apply u, product_append, Matrix.mul_apply]
        · simp only [v, Function.update_of_ne hx, f]
      rw [cycleProduct_succ, cycleCount_succ, map_smul, ih, h, smul_comm]

theorem product_nil_same (p : n) : product (letters odd n) [] p p = 1 := by
  rw [product_nil, Matrix.one_apply_eq]

theorem product_nil_other {p q : n} (h : p ≠ q) : product (letters odd n) [] p q = 0 := by
  rw [product_nil, Matrix.one_apply_ne h]

/-- For single letters the values are sums of monomials. -/
theorem cycleValue_letters {r : ℕ} (π : Perm (Fin r)) (i : Fin r → I) :
    cycleValue odd n π (fun s => [i s]) =
      ∑ p : Fin r → n, mono (entryOdd odd n) fun s => (i s, p s, p (π s)) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  refine congrArg (fun l : Fin r → Entries odd n => (List.ofFn l).prod) (funext fun s => ?_)
  rw [product_cons, product_nil, mul_one]
  rfl

end Value

/-- The element for the empty words. -/
theorem cycleProduct_empty {r : ℕ} (π : Perm (Fin r)) :
    cycleProduct odd π (fun _ => []) = word odd [] ^ cycleCount π := by
  induction r with
  | zero => rw [cycleProduct, cycleCount, pow_zero]
  | succ r ih =>
    obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
    refine Fin.cases ?_ (fun u => ?_) p
    · rw [cycleProduct_fixed, cycleCount_fixed, pow_succ']
      exact congrArg _ (ih e)
    · rw [cycleProduct_succ, cycleCount_succ, show deg odd [] = 0 from rfl, zero_mul, pow_zero, one_smul]
      refine Eq.trans (congrArg (cycleProduct odd e) (funext fun x => ?_)) (ih e)
      by_cases hx : x = e.symm u
      · subst hx
        rw [Function.update_self]
        rfl
      · rw [Function.update_of_ne hx]
        rfl

/-- The number of index functions which are constant along the cycles. -/
theorem cycleCount_power (N : ℕ) {r : ℕ} (π : Perm (Fin r)) : (N : ℂ) ^ cycleCount π =
    ∑ p : Fin r → Fin N, ∏ s, if p s = p (π s) then (1 : ℂ) else 0 := by
  let odd : Unit → Bool := fun _ => false
  have h := congrArg (Pairing.Operator.constant (entryOdd odd (Fin N)) 0)
    (value_cycleProduct odd (n := Fin N) 1 π fun _ => [])
  rw [cycleProduct_empty, map_pow, value_empty, map_pow, AlgHom.commutes, one_mul, Fintype.card_fin,
    one_pow, one_smul, cycleValue, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun p _ => ?_)
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Function.comp_apply]
  by_cases hs : p s = p (π s)
  · rw [ite_eq_left hs, ← hs, product_nil_same, map_one]
  · rw [ite_eq_right hs, product_nil_other odd hs, map_zero]

end HTProof.Strings
