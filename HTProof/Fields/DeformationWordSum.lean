module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Collecting like words before an ordered expansion

The outputs can depend arbitrarily on the ordered list of letters and
linearly on the product of their coefficients. Repeated independent
choices may then be summed one slot at a time. This works in a
noncommutative parameter algebra.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open scoped Classical
variable {R X M α : Type} [Ring R] [Algebra ℂ R]
  [AddCommGroup M] [Module ℂ M] [Fintype α] {n : ℕ}

namespace WordSum

def ordered (w : α → X) (c : α → R) (F : (Fin n → X) → R →ₗ[ℂ] M) :=
  ∑ e : Fin n → α, F (w ∘ e) (List.ofFn (c ∘ e)).prod

theorem succ (w : α → X) (c : α → R) (F : (Fin (n+1) → X) → R →ₗ[ℂ] M) :
    ordered w c F = ∑ i, ordered w c (fun e : Fin n → X =>
      (F (Fin.cons (w i) e)).comp (LinearMap.mulLeft ℂ (c i))) := by
  rw [ordered,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => α)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  have hw : w ∘ (Fin.consEquiv (fun _ : Fin (n+1) => α)) (i,e) =
      Fin.cons (w i) (w ∘ e) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rw [hw,List.ofFn_succ,List.prod_cons]
  simp only [Function.comp_apply,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,
    LinearMap.comp_apply,LinearMap.mulLeft_apply]
  rfl

end WordSum

end HTProof.Pairing.Defect
end
