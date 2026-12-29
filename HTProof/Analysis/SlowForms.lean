module

public import HTProof.Analysis.GaussianBounds

/-!
# Forms which grow slower than every exponential of an energy

Layer A, for statement U8(d) of `SPEC.md` with a defect (section 7). The notion `Slow p` of
`Analysis/GaussianBounds.lean` is extended to functions with values in a Grassmann algebra:
`SlowForm p f` says that `l ∘ f` grows slowly for every linear functional `l`. Constants, sums,
products and ordered products of such forms have this property (`SlowForm.constant`, `SlowForm.add`,
`SlowForm.mul`, `SlowForm.list_prod`, `SlowForm.ordered`).
-/

@[expose] public section
noncomputable section
namespace HTProof
open Grassmann

variable {E J α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : E → ℝ}

/-- A product of finitely many slowly growing functions grows slowly. -/
theorem Slow.list_prod (hp : ∀ x, 0 ≤ p x) (u : List α) (F : α → E → ℂ)
    (h : ∀ i ∈ u, Slow p (F i)) : Slow p (fun x => (u.map fun i => F i x).prod) := by
  induction u with
  | nil => simpa using Slow.constant hp 1
  | cons i u ih => exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

/-- **The form `f` grows slower than every exponential of `p`**: this holds for `l ∘ f` with every
linear functional `l` on the Grassmann algebra (see `Slow`). -/
def SlowForm (p : E → ℝ) (f : E → Grassmann J) :=
  ∀ l : Grassmann J →ₗ[ℂ] ℂ, Slow p (fun x => l (f x))

namespace SlowForm

variable {f g : E → Grassmann J}

/-- A constant form grows slowly, if `p ≥ 0`. -/
theorem constant (hp : ∀ x, 0 ≤ p x) (a : Grassmann J) : SlowForm p (fun _ => a) :=
  fun l => Slow.constant hp (l a)

/-- The sum of two slowly growing forms grows slowly. -/
theorem add (hf : SlowForm p f) (hg : SlowForm p g) :
    SlowForm p (fun x => f x + g x) := by
  intro l
  simp only [map_add]
  exact (hf l).add (hg l)

/-- The product of a slowly growing function and a slowly growing form grows slowly. -/
theorem smul {u : E → ℂ} (hu : Slow p u) (hf : SlowForm p f) :
    SlowForm p (fun x => u x • f x) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact hu.mul (hf l)

variable [LinearOrder J] [Fintype J]

/-- The product of two slowly growing forms grows slowly. -/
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

/-- An ordered product of slowly growing forms, in the order of a list, grows slowly. -/
theorem list_prod (hp : ∀ x, 0 ≤ p x) (u : List α) (F : α → E → Grassmann J)
    (h : ∀ i ∈ u, SlowForm p (F i)) :
    SlowForm p (fun x => (u.map fun i => F i x).prod) := by
  induction u with
  | nil => simpa using SlowForm.constant hp (1 : Grassmann J)
  | cons i u ih => exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

/-- An ordered product of `n` slowly growing forms grows slowly. -/
theorem ordered (hp : ∀ x, 0 ≤ p x) {n : ℕ} (F : Fin n → E → Grassmann J)
    (h : ∀ i, SlowForm p (F i)) : SlowForm p (fun x => (List.ofFn fun i => F i x).prod) := by
  simp_rw [List.ofFn_eq_map]
  exact list_prod hp _ _ fun i _ => h i

end SlowForm
end HTProof
end
