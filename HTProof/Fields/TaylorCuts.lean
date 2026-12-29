module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Sums over tuples and subsets of their positions

Layer A of `SPEC.md` by content: no graph and no field appears here. It is used for statements D1
and D3. Let `K` be a function of two tuples, of the lengths `i` and `j`, with entries in a finite
set, and let `weight K i j` be its sum over all tuples, divided by `i! j!`. **The sum of `weight K
(n-j) j` over `j` is the sum over all tuples of length `n` and all subsets `B` of their positions,
divided by `n!`** (`diagonal_sum_eq`). Here the entries with positions in `B` are the second tuple.
This is the product rule for exponential generating functions.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Taylor

open scoped Classical

variable {β M : Type} [Fintype β] [AddCommGroup M] [Module ℂ M] {n : ℕ}

/-- A tuple as the pair of its entries with positions outside of `B` and in `B`. -/
def splitTuple (B : Finset (Fin n)) :
    (Fin n → β) ≃ (Fin Bᶜ.card → β) × (Fin B.card → β) :=
  let e := ((B.orderIsoOfFin rfl).toEquiv.sumCongr
    ((Bᶜ.orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)))).trans
        (Equiv.sumCompl (fun i => i ∈ B))
  ((Equiv.arrowCongr e.symm (Equiv.refl β)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans (Equiv.prodComm _ _)

/-- The functions of two tuples of any lengths. -/
abbrev Family (β M : Type) := ∀ i j : ℕ, (Fin i → β) → (Fin j → β) → M

variable (K : Family β M)

/-- The value of `K` for the entries with positions outside of `B` and in `B`. -/
def cutValue (e : Fin n → β) (B : Finset (Fin n)) :=
  K Bᶜ.card B.card (e ∘ Bᶜ.orderEmbOfFin rfl) (e ∘ B.orderEmbOfFin rfl)

/-- The sum of `K` over all tuples of the lengths `i` and `j`. -/
def total (i j : ℕ) := ∑ e, ∑ g, K i j e g

omit [Module ℂ M] in
/-- For a fixed subset the sum over the tuples of length `n` is the sum over the two parts. -/
theorem split_sum (B : Finset (Fin n)) :
    ∑ e : Fin n → β, cutValue K e B = total K Bᶜ.card B.card := by
  let F : (Fin Bᶜ.card → β) × (Fin B.card → β) → M :=
    fun z => K Bᶜ.card B.card z.1 z.2
  rw [total,← Fintype.sum_prod_type F]
  exact Fintype.sum_equiv (splitTuple B) _ F fun _ => rfl

/-- This sum, divided by `i! j!`. -/
def weight (i j : ℕ) :=
  (Nat.factorial i : ℂ)⁻¹ • ((Nat.factorial j : ℂ)⁻¹ • total K i j)

private theorem normalization (j : ℕ) (hj : j ≤ n) :
    (Nat.factorial n : ℂ)⁻¹ * (Nat.choose n j : ℂ) =
      (Nat.factorial (n-j) : ℂ)⁻¹ * (Nat.factorial j : ℂ)⁻¹ := by
  have he := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_mul_factorial_mul_factorial hj)
  push_cast at he
  have hn : (Nat.factorial n : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hi : (Nat.factorial (n-j) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hk : (Nat.factorial j : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  linear_combination he

/-- **Sums over pairs of tuples** are sums over tuples and subsets of their positions. -/
theorem diagonal_sum_eq (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), weight K (n-j) j =
      (Nat.factorial n : ℂ)⁻¹ • ∑ e : Fin n → β, ∑ B, cutValue K e B := by
  have h : ∑ e : Fin n → β, ∑ B, cutValue K e B =
      ∑ B : Finset (Fin n), total K (n-B.card) B.card := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ B : Finset (Fin n), n-B.card = Bᶜ.card by
      intro B; rw [Finset.card_compl,Fintype.card_fin],← split_sum]
  rw [h,← Finset.powerset_univ,Finset.sum_powerset,Finset.card_univ,Fintype.card_fin,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_powersetCard j _ (fun s => total K (n-s) s),Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,normalization _ (Nat.le_of_lt_succ
      (Finset.mem_range.mp hj)),weight,smul_smul]

/-- So the sum over the lengths vanishes if for every tuple the sum over the subsets does. -/
theorem diagonal_sum (hc : ∀ e : Fin n → β, ∑ B, cutValue K e B = 0) :
    ∑ j ∈ Finset.range (n+1), weight K (n-j) j = 0 := by
  rw [diagonal_sum_eq,Finset.sum_eq_zero (fun e _ => hc e),smul_zero]

end HTProof.Pairing.Taylor
end
