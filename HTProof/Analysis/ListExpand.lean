module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Ordered products of sums

Layer A of `SPEC.md`: no graph and no field appears here.

`prod_map_add_eq_sum`: in a ring which need not be commutative, the ordered product of the sums
`A i + B i` over a list without repetition is the sum, over the subsets `D` of the list, of the
ordered products with `B i` for `i ∈ D` and `A i` otherwise.
-/

@[expose] public section

namespace HTProof

variable {κ : Type*} [DecidableEq κ]

theorem prod_map_add_eq_sum {R : Type*} [Ring R] (l : List κ) (hl : l.Nodup) (A B : κ → R) :
    (l.map fun i => A i + B i).prod
      = ∑ D ∈ l.toFinset.powerset, (l.map fun i => if i ∈ D then B i else A i).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' := (List.nodup_cons.mp hl).2
    have ha' : a ∉ l.toFinset := by simpa using ha
    rw [List.toFinset_cons, Finset.sum_powerset_insert ha']
    simp only [List.map_cons, List.prod_cons]
    rw [ih hl', add_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun D hD => ?_
      have haD : a ∉ D := fun h => ha' (Finset.mem_powerset.mp hD h)
      simp only [haD, ↓reduceIte]
    · refine Finset.sum_congr rfl fun D hD => ?_
      simp only [Finset.mem_insert, true_or, ↓reduceIte]
      congr 2
      refine List.map_congr_left fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      simp only [hia, false_or]

omit [DecidableEq κ] in
/-- Scalars come out of an ordered product. -/
theorem prod_map_smul {S R : Type*} [CommSemiring S] [Semiring R] [Algebra S R] (l : List κ)
    (r : κ → S) (u : κ → R) :
    (l.map fun i => r i • u i).prod = (l.map r).prod • (l.map u).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, smul_mul_smul_comm]

end HTProof
