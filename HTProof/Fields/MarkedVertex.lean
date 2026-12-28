module

public import HTProof.Fields.InsertionSigns
public import HTProof.Fields.MatchingLoops

/-!
# The marked vertex in the exponential sum

Layer F, statement F1. At fixed inner arity s and r remaining vertices,
the original list has r+s entries. The outer operation has r+1 slots,
one occupied by the inner operation. This accounts for the two
factorials after reindexing. Relabelling invariance of the evaluated
summands is an explicit hypothesis.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph
open scoped Classical

theorem factorials (r s : ℕ) :
    (Nat.factorial (r+s) : ℂ)⁻¹ * (Nat.choose (r+s) s : ℂ) =
      (Nat.factorial (r+1) : ℂ)⁻¹ * ((Nat.factorial s : ℂ)⁻¹ * (r+1 : ℂ)) := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℂ)
    (Nat.add_choose_mul_factorial_mul_factorial r s)
  push_cast at h
  have h₁ : (Nat.factorial (r+s) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h₂ : (Nat.factorial r : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h₃ : (Nat.factorial s : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h₄ : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  rw [Nat.factorial_succ r]
  push_cast
  field_simp
  linear_combination h

/-- A block in the labelled sum corresponds to a marked slot in
the sum of compositions. The last slot is used as representative. -/
theorem marked_vertex {A : Type} [AddCommGroup A] [Module ℂ A] (r s : ℕ)
    (block : Finset (Fin (r+s)) → A) (slot : Fin (r+1) → A)
    (hb : ∀ C, C.card = s → block C = slot (Fin.last r))
    (hs : ∀ i, slot i = slot (Fin.last r)) :
    (Nat.factorial (r+s) : ℂ)⁻¹ • (∑ C ∈ Finset.univ.powersetCard s, block C) =
      (Nat.factorial (r+1) : ℂ)⁻¹ • ((Nat.factorial s : ℂ)⁻¹ • ∑ i, slot i) := by
  have h₁ : (∑ C ∈ Finset.univ.powersetCard s, block C) =
      ∑ _C ∈ (Finset.univ : Finset (Fin (r+s))).powersetCard s, slot (Fin.last r) :=
    Finset.sum_congr rfl fun C hC => hb C (Finset.mem_powersetCard.mp hC).2
  have h₂ : (∑ i, slot i) = ∑ _i : Fin (r+1), slot (Fin.last r) :=
    Finset.sum_congr rfl fun i _ => hs i
  rw [h₁, h₂, Finset.sum_const, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul, ← mul_smul,
    ← mul_smul, factorials]
  push_cast
  simp only [mul_assoc]

variable {n l H T : ℕ} {w : Fin l → Fin n}

/-- The inner diagonal times the signs of the vertex and edge shuffles. -/
noncomputable def blockSign {m : ℕ} (G : Graph n m) (C : Finset (Fin n)) (d : ℕ) :=
  (-1 : ℂ) ^ (d * (C.card - 1)) * shuffleSign d Cᶜ C *
    shuffleSign (d - 1) (G.edgeSet C) (G.edgeSet C)ᶜ

/-- Reindex the signed sum for a fixed marked block, allowing a
noncommutative algebra of coefficients and a further quotient condition. -/
theorem signed_sum_cut {A : Type} [Ring A] [Algebra ℂ A] (C : Finset (Fin n))
    (hd : 0 < H + T) (Q : ∀ b, Graph (Cᶜ.card + 1) b → Prop)
    (hbar : A) (F : Matching w → A) :
    (∑ p, if accepts (graph p) C H T Q then hbar ^ loops n p.val.card *
      ((graph p).insertionSign C (H+T) • F p) else 0) =
      ∑ a : Inside w C, ∑ b : Outside C a.val,
        if acceptsPair C H T Q a b then hbar ^ loops C.card a.val.val.card *
          (hbar ^ loops (Cᶜ.card + 1) b.val.val.card *
            (blockSign (graph (glue C ⟨a,b⟩)) C (H+T) • F (glue C ⟨a,b⟩))) else 0 := by
  rw [← sum_connected C hd Q hbar (fun p => blockSign (graph p) C (H+T) • F p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  split
  · next h =>
      obtain ⟨i,hi⟩ := h.2.1
      have hc := ((graph p).mem_edgeSet C i).mp hi
      rw [field_sign (graph p) C ⟨_,hc.1⟩ hd]
      rfl
  · rfl

end HTProof.Pairing
