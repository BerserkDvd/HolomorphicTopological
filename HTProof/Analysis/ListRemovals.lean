module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums over the ways to remove one member of a list

Layer A of `SPEC.md`: no graph and no field appears here. It is used for statement D13, where one
letter of a word is joined to a source.

For a function `f` of a member of a list and of a list, `removalSum f K` is the sum of `f x K'` over
the members `x` of `K`, where `K'` is `K` without `x`.
-/

@[expose] public section
noncomputable section

namespace HTProof

variable {α M : Type} [AddCommGroup M]

/-- The sum of `f x K'` over the members `x` of the list, where `K'` is the list without `x`. -/
def removalSum (f : α → List α → M) : List α → M
  | [] => 0
  | y :: K => f y K + removalSum (fun x K' => f x (y :: K')) K

theorem removalSum_eq (f : α → List α → M) (K : List α) :
    ∑ i : Fin K.length, f K[i] (K.eraseIdx i) = removalSum f K := by
  induction K generalizing f with
  | nil => rfl
  | cons y K ih =>
    exact (Fin.sum_univ_succ _).trans (congrArg (f y K + ·) (ih fun x K' => f x (y :: K')))

theorem removalSum_map {β : Type} (g : β → α) (f : α → List α → M) (K : List β) :
    removalSum f (K.map g) = removalSum (fun x K' => f (g x) (K'.map g)) K := by
  induction K generalizing f with
  | nil => rfl
  | cons y K ih => rw [List.map_cons, removalSum, removalSum, ih]; rfl

theorem removalSum_congr {f g : α → List α → M} {K : List α}
    (h : ∀ x ∈ K, ∀ K', f x K' = g x K') : removalSum f K = removalSum g K := by
  induction K generalizing f g with
  | nil => rfl
  | cons y K ih =>
    rw [removalSum, removalSum, h y List.mem_cons_self,
      ih fun x hx K' => h x (List.mem_cons_of_mem _ hx) _]

end HTProof
end
