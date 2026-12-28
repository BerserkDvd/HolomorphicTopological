module

public import HTProof.Analysis.TopWedge
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Ordered products of one-forms and determinants

Layer A of `SPEC.md`: no graph and no field appears here.

* `Grassmann.berezin_triangular`: the Berezin integral over the generators `g i` of the ordered
  product of the one-forms `v i`, if `v i'` has no component along `g i` for `i` before `i'`. It
  is the product of the components of `v i` along `g i`. The other components do not matter, and
  the integral passes to a factor which contains no `g i`.
* `Grassmann.mul_prod_ι_congr`: the one-forms of a product may be changed by one-forms which are
  annihilated by a factor in front.
* `Grassmann.coeff_univ_prod_ι`: the top coefficient of the product of as many one-forms as there
  are generators is the determinant of their components.
* `det_flow` and `det_conserved`: determinants for matrices with one more row than columns whose
  rows add up to zero, such as the components of conserved momenta.
-/

@[expose] public section

namespace HTProof

namespace Grassmann

variable {J κ : Type*}

/-- A contraction annihilates an ordered product of one-forms which have no component along the
generator, times an element which it annihilates. -/
theorem contract_prod_ι_mul (j : J) (l : List κ) (v : κ → J → ℂ) (hv : ∀ i ∈ l, v i j = 0)
    (ω : Grassmann J) (hω : contract j ω = 0) :
    contract j ((l.map fun i => ExteriorAlgebra.ι ℂ (v i)).prod * ω) = 0 := by
  induction l with
  | nil => simpa using hω
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, contract_ι_mul, hv i List.mem_cons_self,
      zero_smul, ih fun i hi => hv i (List.mem_cons_of_mem _ hi), mul_zero, sub_zero]

/-- **The Berezin integral of a triangular product of one-forms.** -/
theorem berezin_triangular (l : List κ) (g : κ → J) (v : κ → J → ℂ)
    (h : l.Pairwise fun i i' => v i' (g i) = 0) (ω : Grassmann J)
    (hω : ∀ i ∈ l, contract (g i) ω = 0) :
    berezin (l.map g) ((l.map fun i => ExteriorAlgebra.ι ℂ (v i)).prod * ω) =
      (l.map fun i => v i (g i)).prod • ω := by
  induction l with
  | nil => simp [berezin]
  | cons i l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    simp only [List.map_cons, List.prod_cons, berezin, LinearMap.comp_apply]
    rw [mul_assoc, contract_ι_mul, contract_prod_ι_mul _ _ _ h1 _ (hω i List.mem_cons_self),
      mul_zero, sub_zero, map_smul, ih h2 fun i hi => hω i (List.mem_cons_of_mem _ hi), smul_smul]

/-- An ordered product of one-forms is annihilated by each of them. -/
theorem prod_map_ι_mul_eq_zero (l : List κ) (v : κ → J → ℂ) {i : κ} (hi : i ∈ l) :
    (l.map fun i => ExteriorAlgebra.ι ℂ (v i)).prod * ExteriorAlgebra.ι ℂ (v i) = 0 := by
  have h := prod_mul_prod_comm (l.map v) [v i]
  rw [List.map_singleton, List.prod_singleton, List.map_map,
    ← List.map_map (g := ExteriorAlgebra.ι ℂ) (f := v), ι_mul_prod_map_ι_eq_zero _ _
      (List.mem_map_of_mem hi), smul_zero] at h
  rwa [List.map_map] at h

/-- The one-forms of an ordered product may be changed by one-forms which are annihilated by a
factor in front. -/
theorem mul_prod_ι_congr (P : Grassmann J) (l : List κ) (u v : κ → J → ℂ)
    (h : ∀ i ∈ l, P * ExteriorAlgebra.ι ℂ (u i - v i) = 0) :
    P * (l.map fun i => ExteriorAlgebra.ι ℂ (u i)).prod =
      P * (l.map fun i => ExteriorAlgebra.ι ℂ (v i)).prod := by
  induction l generalizing P with
  | nil => rfl
  | cons i l ih =>
    have hi := h i List.mem_cons_self
    rw [map_sub, mul_sub, sub_eq_zero] at hi
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc, hi, ← mul_assoc]
    refine ih _ fun k hk => ?_
    rw [mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (v i) (u k - v k)),
      mul_neg, ← mul_assoc, h k (List.mem_cons_of_mem _ hk), zero_mul, neg_zero]

/-- **The top coefficient** of the product of `N` one-forms in `N` generators is the determinant
of their components. -/
theorem coeff_univ_prod_ι {N : ℕ} (v : Fin N → Fin N → ℂ) :
    coeff Finset.univ (List.ofFn fun i => ExteriorAlgebra.ι ℂ (v i)).prod =
      (Matrix.of v).det := by
  let f := (coeff (J := Fin N) Finset.univ).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ N)
  have h1 : ExteriorAlgebra.ιMulti ℂ N (Pi.basisFun ℂ (Fin N)) = monomial Finset.univ := by
    rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_eq_map, monomial_sorted, Fin.sort_univ]
    exact congrArg List.prod (List.map_congr_left fun i _ => by rw [Pi.basisFun_apply, θ])
  have h2 : f (Pi.basisFun ℂ (Fin N)) = 1 :=
    (congrArg (coeff Finset.univ) h1).trans (by simp [coeff])
  have h := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det (Pi.basisFun ℂ (Fin N)) f) v
  rw [h2, one_smul, Pi.basisFun_det] at h
  rw [← ExteriorAlgebra.ιMulti_apply]
  exact h

end Grassmann

section Determinants

variable {R : Type*} [CommRing R] {n : ℕ}

/-- If the rows of a matrix with one more row than columns add up to zero, the determinant with an
additional first column is the sum of this column times the minor without the last row. -/
theorem det_cons_column {A : Fin (n + 1) → Fin n → R} (hA : ∀ v, ∑ e, A e v = 0)
    (t : Fin (n + 1) → R) : (Matrix.of fun e => (Fin.cons (t e) (A e) : Fin (n + 1) → R)).det =
      (-1) ^ n * (∑ e, t e) * (Matrix.of fun e : Fin n => A e.castSucc).det := by
  rw [Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det _ (Fin.last n) 0
    (Fin.cases (fun h => absurd rfl h) fun v _ => hA v), Fin.val_last, Fin.val_zero, add_zero]
  congr 2
  ext e v
  simp

/-- Let the rows of `A` add up to zero, let `∑ e, J e a * A e v = Λ v a` and
`∑ e, J e a * t e = 0`. Then the determinant with the rows `δ (e₀, e)` and `J e a`, times the one
of `det_cons_column`, is `t e₀ * det Λ`. -/
theorem det_flow {A J : Fin (n + 1) → Fin n → R} {Λ : Fin n → Fin n → R} {t : Fin (n + 1) → R}
    (hA : ∀ v, ∑ e, A e v = 0) (hJ : ∀ a v, ∑ e, J e a * A e v = Λ v a)
    (ht : ∀ a, ∑ e, J e a * t e = 0) (e₀ : Fin (n + 1)) :
    (Matrix.of (Fin.cons (Pi.single e₀ 1) fun a e => J e a : Fin (n + 1) → Fin (n + 1) → R)).det *
        ((-1) ^ n * (∑ e, t e) * (Matrix.of fun e : Fin n => A e.castSucc).det) =
      t e₀ * (Matrix.of Λ).det := by
  rw [← det_cons_column hA t, ← Matrix.det_mul]
  set M := Matrix.of (Fin.cons (Pi.single e₀ 1) fun a e => J e a : Fin (n + 1) → Fin (n + 1) → R) *
    Matrix.of fun e => Fin.cons (t e) (A e) with hM
  have h0 : M 0 0 = t e₀ := by simp [hM, Matrix.mul_apply, Pi.single_apply]
  have h1 (a : Fin n) : M a.succ 0 = 0 := ht a
  have h2 : M.submatrix (Fin.succAbove 0) Fin.succ = (Matrix.of Λ).transpose := Matrix.ext hJ
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, h0]
  simp only [h1, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, h2, Matrix.det_transpose]

/-- **Conserved momenta.** If the `n + 1` rows of a matrix add up to zero, the determinant of all
rows but the last is alternating in all rows. -/
theorem det_conserved (p : Fin (n + 1) → Fin n → R) (hp : ∀ a, ∑ v, p v a = 0)
    (π : Equiv.Perm (Fin (n + 1))) : (Matrix.of fun v : Fin n => p (π v.castSucc)).det =
      ((Equiv.Perm.sign π : ℤ) : R) * (Matrix.of fun v : Fin n => p v.castSucc).det := by
  let t : Fin (n + 1) → R := Pi.single 0 1
  have ht : ∑ e, t e = 1 := by simp [t]
  have h1 := det_cons_column (A := p ∘ π)
    (fun a => (Equiv.sum_comp π fun v => p v a).trans (hp a)) (t ∘ π)
  have h2 := (Matrix.det_permute π _).trans
    (congrArg (((Equiv.Perm.sign π : ℤ) : R) * ·) (det_cons_column hp t))
  rw [show ∑ e, (t ∘ π) e = 1 from (Equiv.sum_comp π t).trans ht, mul_one] at h1
  rw [ht, mul_one, mul_left_comm] at h2
  exact (isUnit_one.neg.pow n).mul_left_cancel (h1.symm.trans h2)

end Determinants

end HTProof
