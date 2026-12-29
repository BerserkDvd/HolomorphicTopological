module

public import HTProof.Fields.DefectLambdaColors

/-!
# The factorials for tuples with entries of two kinds

Layer F, for statement D8 of `SPEC.md`, section 7. The vector field on the defect is a sum over `n`
words, each from one of the two couplings, with the factor `1/n!`. The formula for `η_Y` in
`SPEC.md` is a sum over `b` words of the coupling in the bulk and `a` words of the coupling on the
defect, with the factor `1/(a! b!)`. The two sums are equal, because the summand is symmetric and
there are `n!/(a! b!)` ways to choose the vertices on the defect. This is `separate_types` for a
symmetric function `F` of tuples with entries in `α` or `β`.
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

/-- The sum of `F` over the tuples with `i` entries in `α`, followed by `j` entries in `β`. -/
def blocks (i j : ℕ) :=
  ∑ x : Fin i → α, ∑ y : Fin j → β,
    F (i+j) (Fin.append (Sum.inl ∘ x) (Sum.inr ∘ y))

omit [Module ℂ M] in
/-- The sum of `byType F` over all pairs of tuples is the sum over the tuples with entries in `α`,
followed by entries in `β`. -/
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
/-- **The sum over the tuples of length `n` with the factor `1/n!`** is the sum over the numbers
`n-j` and `j` of the entries in `α` and in `β`, with the factors `1/(n-j)!` and `1/j!`. -/
theorem separate_types (n : ℕ) :
    (Nat.factorial n : ℂ)⁻¹ • ∑ e, F n e =
      ∑ j ∈ Finset.range (n+1), (Nat.factorial (n-j) : ℂ)⁻¹ •
        ((Nat.factorial j : ℂ)⁻¹ • blocks F (n-j) j) := by
  have H := Taylor.diagonal_sum_eq (byType F) n
  simp only [Taylor.weight,byType_total,type_cut F hs] at H
  simpa using H.symm

end HTProof.Pairing.Defect.Momentum
end
