module

public import HTProof.Fields.DefectLambdaColors

/-!
# The two factorials in the mixed expansion

Section 7, D4. The choices of marked subset supply precisely
the binomial coefficient converting the exponential series into
the series in the two independent input types.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

open Taylor
variable {α β M : Type} [Fintype α] [Fintype β] [AddCommGroup M] [Module ℂ M]
  (F : ∀ j : ℕ, (Fin j → α ⊕ β) → M)
  (hs : ∀ j (e : Fin j → α ⊕ β) (π : Equiv.Perm (Fin j)), F j (e ∘ π) = F j e)

def blocks (i j : ℕ) :=
  ∑ x : Fin i → α, ∑ y : Fin j → β,
    F (i+j) (Fin.append (Sum.inl ∘ x) (Sum.inr ∘ y))

omit [Module ℂ M] in
theorem byType_total (i j : ℕ) : Taylor.total (byType F) i j = blocks F i j := by
  let L : (Fin i → α) × (Fin j → β) → (Fin i → α ⊕ β) × (Fin j → α ⊕ β) :=
    fun z => (Sum.inl ∘ z.1,Sum.inr ∘ z.2)
  have hl : Function.Injective L := by
    intro x y h
    exact Prod.ext (funext fun v => Sum.inl.inj (congrFun (congrArg Prod.fst h) v))
      (funext fun v => Sum.inr.inj (congrFun (congrArg Prod.snd h) v))
  let U := fun z : (Fin i → α ⊕ β) × (Fin j → α ⊕ β) => byType F i j z.1 z.2
  let V := fun z : (Fin i → α) × (Fin j → β) => F (i+j) (Fin.append (L z).1 (L z).2)
  rw [Taylor.total,blocks,← Fintype.sum_prod_type U,← Fintype.sum_prod_type V]
  symm
  apply Fintype.sum_of_injective L hl
  · rintro ⟨x,y⟩ h
    unfold U byType
    split
    · rename_i hh
      exfalso
      have h₁ (a : α ⊕ β) (ha : a.isLeft) : ∃ b, Sum.inl b = a := by cases a <;> simp_all
      have h₂ (a : α ⊕ β) (ha : a.isRight) : ∃ b, Sum.inr b = a := by cases a <;> simp_all
      choose u hu using fun v => h₁ (x v) (hh.1 v)
      choose w hw using fun v => h₂ (y v) (hh.2 v)
      exact h ⟨(u,w),Prod.ext (funext hu) (funext hw)⟩
    · rfl
  · intro z
    simp [V,U,byType,L]

include hs in
theorem separate_types (n : ℕ) :
    (Nat.factorial n : ℂ)⁻¹ • ∑ e, F n e =
      ∑ j ∈ Finset.range (n+1), (Nat.factorial (n-j) : ℂ)⁻¹ •
        ((Nat.factorial j : ℂ)⁻¹ • blocks F (n-j) j) := by
  have H := Taylor.diagonal_sum_eq (byType F) n
  simp only [Taylor.weight,byType_total,type_cut F hs] at H
  simpa using H.symm

end HTProof.Pairing.Defect.Momentum
end
