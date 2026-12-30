module

public import HTProof.Fields.TwoWords

/-!
# Ordered products of sums, and products with one more factor

Layer F, statement F2 of `SPEC.md`. Two rules for the ordered product `f 0 * f 1 * ⋯` of elements
of an associative algebra (`orderedProduct`).

* `orderedProduct_sum`: an ordered product of sums is the sum over the choices of the terms.
* `orderedProduct_snoc`: the product with one more factor at the end.
-/

@[expose] public section

namespace HTProof.Pairing

/-- **An ordered product of sums** is the sum over all choices of a term in each factor. -/
theorem orderedProduct_sum {A β : Type} [Ring A] [Fintype β] {k : ℕ} (x : Fin k → β → A) :
    orderedProduct (fun i => ∑ j, x i j) = ∑ f : Fin k → β, orderedProduct fun i => x i (f i) := by
  induction k with
  | zero => exact (Fintype.sum_unique fun _ : Fin 0 → β => (1 : A)).symm
  | succ k ih =>
    rw [orderedProduct, ih, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      ← (Fin.consEquiv fun _ => β).sum_comp]
    rfl

/-- The product with one more factor at the end. -/
theorem orderedProduct_snoc {A : Type} [Ring A] {n : ℕ} (L : Fin n → A) (y : A) :
    orderedProduct (Fin.snoc L y : Fin (n+1) → A) = orderedProduct L * y := by
  refine (orderedProduct_append (k := n) (l := 1) _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact congrArg orderedProduct (funext fun i => Fin.snoc_castSucc (α := fun _ => A) _ _ _)
  · exact (mul_one _).trans (Fin.snoc_last (α := fun _ => A) _ _)

end HTProof.Pairing
end
