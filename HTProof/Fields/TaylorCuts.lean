module

public import HTProof.Fields.MarkedVertex

/-!
# Unpolarizing a cut at a fixed total arity

Layer D, statement D1. A tuple indexed by all vertices gives
independent ordered tuples on a block and its complement. Group
the cuts by cardinality. The binomial coefficient converts the
factorial of the total arity into the two separate denominators.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Taylor

open scoped Classical

variable {β M : Type} [Fintype β] [AddCommGroup M] [Module ℂ M] {n : ℕ}

def splitTuple (B : Finset (Fin n)) :
    (Fin n → β) ≃ (Fin Bᶜ.card → β) × (Fin B.card → β) :=
  let e := ((B.orderIsoOfFin rfl).toEquiv.sumCongr
    ((Bᶜ.orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)))).trans
        (Equiv.sumCompl (fun i => i ∈ B))
  ((Equiv.arrowCongr e.symm (Equiv.refl β)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans (Equiv.prodComm _ _)

abbrev Family (β M : Type) := ∀ i j : ℕ, (Fin i → β) → (Fin j → β) → M

variable (K : Family β M)

def cutValue (e : Fin n → β) (B : Finset (Fin n)) :=
  K Bᶜ.card B.card (e ∘ Bᶜ.orderEmbOfFin rfl) (e ∘ B.orderEmbOfFin rfl)

def total (i j : ℕ) := ∑ e, ∑ g, K i j e g

omit [Module ℂ M] in
theorem split_sum (B : Finset (Fin n)) :
    ∑ e : Fin n → β, cutValue K e B = total K Bᶜ.card B.card := by
  let F : (Fin Bᶜ.card → β) × (Fin B.card → β) → M :=
    fun z => K Bᶜ.card B.card z.1 z.2
  rw [total,← Fintype.sum_prod_type F]
  exact Fintype.sum_equiv (splitTuple B) _ F fun _ => rfl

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

theorem diagonal_sum (hc : ∀ e : Fin n → β, ∑ B, cutValue K e B = 0) :
    ∑ j ∈ Finset.range (n+1), weight K (n-j) j = 0 := by
  rw [diagonal_sum_eq,Finset.sum_eq_zero (fun e _ => hc e),smul_zero]

end HTProof.Pairing.Taylor
end
