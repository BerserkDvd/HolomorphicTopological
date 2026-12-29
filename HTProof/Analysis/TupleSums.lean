module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Sums over tuples with coefficients in an algebra

Layer A of `SPEC.md`: no graph and no field appears here. Let `w_i` be elements of a set `X`, for
example words, with coefficients `c_i` in an algebra `R` which need not be commutative. Let `F` be a
function of `n` elements of `X` whose values are linear functions of one coefficient. The sum over
all tuples `(w_(e 1), …, w_(e n))` of the values of `F`, at the product of the coefficients in the
order of the tuple, is `sumTuples w c F`.

* `sumTuples_succ` separates the sum over the first entry.
* `sumTuples_congr`: two families have the same sums for all `F` if they have the same sums `∑ L(w_i,
  c_i)` for all functions `L` which are linear in the coefficient.
* `sumTuples_congr_slots`: for one function `F` it is enough to compare the sums over one entry of
  the tuple, when the other entries are fixed and the coefficients before and after this entry are
  any elements of `R`. So no coefficient has to be moved past another one.
-/

@[expose] public section
noncomputable section
namespace HTProof
open Function
open scoped Classical
variable {R X M α β : Type} [Ring R] [Algebra ℂ R]
  [AddCommGroup M] [Module ℂ M] [Fintype α] [Fintype β] {n : ℕ}

/-- **The sum over all tuples of `n` members of a family** of the values of `F`, at the product of
their coefficients in the order of the tuple. -/
def sumTuples (w : α → X) (c : α → R) (F : (Fin n → X) → R →ₗ[ℂ] M) :=
  ∑ e : Fin n → α, F (w ∘ e) (List.ofFn (c ∘ e)).prod

/-- The sum over the tuples of length `n+1` is the sum over the first entry of the sums over the
tuples of the other entries. -/
theorem sumTuples_succ (w : α → X) (c : α → R) (F : (Fin (n+1) → X) → R →ₗ[ℂ] M) :
    sumTuples w c F = ∑ i, sumTuples w c (fun e : Fin n → X =>
      (F (Fin.cons (w i) e)).comp (LinearMap.mulLeft ℂ (c i))) := by
  rw [sumTuples,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => α)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  have hw : w ∘ (Fin.consEquiv (fun _ : Fin (n+1) => α)) (i,e) =
      Fin.cons (w i) (w ∘ e) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rw [hw,List.ofFn_succ,List.prod_cons]
  simp only [Function.comp_apply,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,
    LinearMap.comp_apply,LinearMap.mulLeft_apply]
  rfl

/-- **Two families have the same sums over tuples** if they have the same sums `∑ L(w_i, c_i)` for
all functions `L` which are linear in the coefficient. -/
theorem sumTuples_congr (w : α → X) (c : α → R) (v : β → X) (b : β → R)
    (he : ∀ L : X → R →ₗ[ℂ] M, ∑ i, L (w i) (c i) = ∑ j, L (v j) (b j))
    (F : (Fin n → X) → R →ₗ[ℂ] M) : sumTuples w c F = sumTuples v b F := by
  induction n with
  | zero =>
    rw [sumTuples,sumTuples,Fintype.sum_unique,Fintype.sum_unique,List.ofFn_zero,List.ofFn_zero]
    rw [Subsingleton.elim (w ∘ default : Fin 0 → X) (v ∘ default)]
  | succ n ih =>
    rw [sumTuples_succ,sumTuples_succ]
    simp_rw [ih]
    let L (x : X) : R →ₗ[ℂ] M :=
      ∑ e : Fin n → β, (F (Fin.cons x (v ∘ e))).comp
        (LinearMap.mulRight ℂ (List.ofFn (b ∘ e)).prod)
    simpa only [L,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply,sumTuples] using he L

/-- **Comparison of the sums for one function `F`.** If the sums over one entry of the tuple agree,
for every place `i` of this entry, for all other entries `z` and all coefficients `p` before and `q`
after it, then the sums over all tuples agree. -/
theorem sumTuples_congr_slots (w : α → X) (c : α → R) (v : β → X) (b : β → R)
    (F : (Fin n → X) → R →ₗ[ℂ] M)
    (he : ∀ (z : Fin n → X) (i : Fin n) (p q : R),
      ∑ j, F (update z i (w j)) (p * c j * q) =
      ∑ j, F (update z i (v j)) (p * b j * q)) :
    sumTuples w c F = sumTuples v b F := by
  induction n with
  | zero =>
    rw [sumTuples,sumTuples,Fintype.sum_unique,Fintype.sum_unique,List.ofFn_zero,List.ofFn_zero]
    rw [Subsingleton.elim (w ∘ default : Fin 0 → X) (v ∘ default)]
  | succ n ih =>
    rw [sumTuples_succ,sumTuples_succ]
    have hs (i : α) : sumTuples w c (fun e : Fin n → X =>
        (F (Fin.cons (w i) e)).comp (LinearMap.mulLeft ℂ (c i))) =
        sumTuples v b (fun e : Fin n → X =>
        (F (Fin.cons (w i) e)).comp (LinearMap.mulLeft ℂ (c i))) := by
      apply ih
      intro z j p q
      simpa only [LinearMap.comp_apply,LinearMap.mulLeft_apply,Fin.cons_update,mul_assoc]
        using he (Fin.cons (w i) z) j.succ (c i * p) q
    simp_rw [hs,sumTuples,LinearMap.comp_apply,LinearMap.mulLeft_apply]
    rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset β))]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hx : Nonempty X
    · obtain ⟨x⟩ := hx
      simpa only [Fin.update_cons_zero,one_mul] using
        he (Fin.cons x (v ∘ e)) 0 1 (List.ofFn (b ∘ e)).prod
    · have : IsEmpty α := ⟨fun i => hx ⟨w i⟩⟩
      have : IsEmpty β := ⟨fun i => hx ⟨v i⟩⟩
      simp

end HTProof
end
