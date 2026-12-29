module

public import HTProof.Fields.DefectExpansion

/-!
# Tuples with entries of two kinds and subsets of their indices

Layer F, for statement D8 of `SPEC.md`, section 7. The vector field on the defect is a sum over
tuples of words, and each word belongs to the coupling in the bulk or to the coupling on the defect.
This file treats a symmetric function `F` of tuples whose entries are in `α` or in `β`. A tuple is
written as a pair of tuples, for the indices outside a set `A` and in `A`. The function `byType` is
`F`, if the first of them has only entries in `α` and the second one only entries in `β`, and zero
otherwise. So for a tuple `e` only one set `A` contributes, the set of the indices with an entry in
`β` (`type_cut`).
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

open Taylor
variable {α β M : Type} [AddCommGroup M]
  (F : ∀ j : ℕ, (Fin j → α ⊕ β) → M)
  (hs : ∀ j (e : Fin j → α ⊕ β) (π : Equiv.Perm (Fin j)), F j (e ∘ π) = F j e)

/-- The function of two tuples which is the value of `F` on the first tuple followed by the second
one, if the entries of the first one are in `α` and those of the second one in `β`, and zero
otherwise. -/
def byType : Family (α ⊕ β) M := fun i j x y =>
  if (∀ u, (x u).isLeft) ∧ (∀ v, (y v).isRight) then F (i+j) (Fin.append x y) else 0

/-- The order of `n` indices in which those outside `A` come first, followed by those in `A`. -/
def blockOrder (A : Finset (Fin n)) : Fin (Aᶜ.card + A.card) ≃ Fin n :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans
    (((A.orderIsoOfFin rfl).toEquiv.sumCongr
      ((Aᶜ.orderIsoOfFin rfl).toEquiv.trans
        (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)))).trans
          (Equiv.sumCompl (fun i => i ∈ A))))

/-- The entries of a tuple with an index outside `A`, followed by those with an index in `A`, are
the entries in the order `blockOrder A`. -/
theorem block_append (e : Fin n → α ⊕ β) (A : Finset (Fin n)) :
    Fin.append (e ∘ Aᶜ.orderEmbOfFin rfl) (e ∘ A.orderEmbOfFin rfl) =
      e ∘ blockOrder A := by
  funext i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i =>
    rw [finSumFinEquiv_apply_left,Fin.append_left]
    simp [blockOrder]
  | inr i =>
    rw [finSumFinEquiv_apply_right,Fin.append_right]
    simp [blockOrder]

omit [AddCommGroup M] in
include hs in
/-- The function `F` does not change if the indices are renumbered. -/
theorem transport_type (e : Fin n → α ⊕ β) (p : Fin k ≃ Fin n) :
    F k (e ∘ p) = F n e := by
  have h : k = n := by simpa using Fintype.card_congr p
  subst k
  exact hs _ _ _

include hs in
/-- **For the tuple `e` only the set of the indices with an entry in `β` contributes**, with the
value `F e`. -/
theorem type_cut (e : Fin n → α ⊕ β) (A : Finset (Fin n)) :
    cutValue (byType F) e A = if A = marked e then F n e else 0 := by
  have alt (x : α ⊕ β) : x.isLeft ↔ ¬x.isRight := by cases x <;> simp
  have h : ((∀ u, (e (Aᶜ.orderEmbOfFin rfl u)).isLeft) ∧
      (∀ v, (e (A.orderEmbOfFin rfl v)).isRight)) ↔ A = marked e := by
    constructor
    · rintro ⟨hx,hy⟩
      ext i
      simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases hi : i ∈ A
      · obtain ⟨j,hj⟩ := (A.orderIsoOfFin rfl).surjective ⟨i,hi⟩
        have h' : A.orderEmbOfFin rfl j = i := congrArg Subtype.val hj
        exact iff_of_true hi (h' ▸ hy j)
      · obtain ⟨j,hj⟩ := (Aᶜ.orderIsoOfFin rfl).surjective ⟨i,Finset.mem_compl.mpr hi⟩
        have h' : Aᶜ.orderEmbOfFin rfl j = i := congrArg Subtype.val hj
        have hj' := hx j
        rw [h'] at hj'
        exact iff_of_false hi ((alt _).mp hj')
    · rintro rfl
      constructor
      · intro u
        have hv := Finset.mem_compl.mp ((marked e)ᶜ.orderEmbOfFin_mem rfl u)
        exact (alt _).mpr fun hv' => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩)
      · exact fun v => (Finset.mem_filter.mp ((marked e).orderEmbOfFin_mem rfl v)).2
  simp only [cutValue,byType,Function.comp_apply,h,block_append,transport_type F hs]

end HTProof.Pairing.Defect.Momentum
end
