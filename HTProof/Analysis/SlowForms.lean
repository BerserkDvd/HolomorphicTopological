module

public import HTProof.Analysis.GaussianBounds

/-!
# Polynomial form factors in a Gaussian estimate

Layer A, for U8(d). Test the form against arbitrary linear functionals
so the estimates are independent of an ordering of its generators.
-/

@[expose] public section
noncomputable section
namespace HTProof
open Grassmann

variable {E J α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : E → ℝ}

theorem Slow.list_prod (hp : ∀ x, 0 ≤ p x) (u : List α) (F : α → E → ℂ)
    (h : ∀ i ∈ u, Slow p (F i)) : Slow p (fun x => (u.map fun i => F i x).prod) := by
  induction u with
  | nil => simpa using Slow.constant hp 1
  | cons i u ih => exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

def SlowForm (p : E → ℝ) (f : E → Grassmann J) :=
  ∀ l : Grassmann J →ₗ[ℂ] ℂ, Slow p (fun x => l (f x))

namespace SlowForm

variable {f g : E → Grassmann J}

theorem constant (hp : ∀ x, 0 ≤ p x) (a : Grassmann J) : SlowForm p (fun _ => a) :=
  fun l => Slow.constant hp (l a)

theorem add (hf : SlowForm p f) (hg : SlowForm p g) :
    SlowForm p (fun x => f x + g x) := by
  intro l
  simp only [map_add]
  exact (hf l).add (hg l)

theorem smul {u : E → ℂ} (hu : Slow p u) (hf : SlowForm p f) :
    SlowForm p (fun x => u x • f x) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact hu.mul (hf l)

variable [LinearOrder J] [Fintype J]

theorem mul (hf : SlowForm p f) (hg : SlowForm p g) :
    SlowForm p (fun x => f x * g x) := by
  intro l
  have he (x : E) : l (f x * g x) = ∑ I, coeff I (f x) *
      (l ∘ₗ LinearMap.mulLeft ℂ (monomial I)) (g x) := by
    have h : f x = ∑ I, coeff I (f x) • monomial I := (monomial.sum_repr _).symm
    conv_lhs => rw [h]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,
      LinearMap.comp_apply,LinearMap.mulLeft_apply]
  simp_rw [he]
  exact Slow.sum _ _ fun I _ => (hf (coeff I)).mul (hg _)

theorem list_prod (hp : ∀ x, 0 ≤ p x) (u : List α) (F : α → E → Grassmann J)
    (h : ∀ i ∈ u, SlowForm p (F i)) :
    SlowForm p (fun x => (u.map fun i => F i x).prod) := by
  induction u with
  | nil => simpa using SlowForm.constant hp (1 : Grassmann J)
  | cons i u ih => exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

theorem ordered (hp : ∀ x, 0 ≤ p x) {n : ℕ} (F : Fin n → E → Grassmann J)
    (h : ∀ i, SlowForm p (F i)) : SlowForm p (fun x => (List.ofFn fun i => F i x).prod) := by
  simp_rw [List.ofFn_eq_map]
  exact list_prod hp _ _ fun i _ => h i

end SlowForm
end HTProof
end
