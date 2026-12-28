module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic

/-!
# Integration by parts for products of distinct linear functions

Layer A of `SPEC.md`: no graph and no field appears here.

Let `W` be a weight and `S i` linear functions such that the derivative of `W` along some
direction is a multiple of `S j * W`. Then the integral of a product of distinct `S i` against
`W` reduces to the integrals of the products with two factors removed
(`Moment.recursion`). The coefficients of the reduction determine all these integrals up to one
common factor (`Moment.unique`). Squares of the `S i` do not occur, so the two weights to be
compared need not agree on them.
-/

@[expose] public section

namespace HTProof.Moment

open MeasureTheory

variable {κ : Type*} [DecidableEq κ]

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {S : κ → X →L[ℝ] ℂ} {W : X → ℂ}

theorem recursion (hW : Differentiable ℝ W)
    (hi : ∀ A : Finset κ, Integrable (fun x => (∏ i ∈ A, S i x) * W x) μ)
    {j : κ} {v : X} {a : ℂ} (hv : ∀ x, fderiv ℝ W x v = -(a * (S j x * W x)))
    {A : Finset κ} (hj : j ∉ A) :
    a * ∫ x, (∏ i ∈ insert j A, S i x) * W x ∂μ =
      ∑ i ∈ A, S i v * ∫ x, (∏ k ∈ A.erase i, S k x) * W x ∂μ := by
  have hf (x : X) := HasFDerivAt.finsetProd (u := A) (x := x) (g := fun i x => S i x)
    (g' := fun i => S i) (fun i _ => (S i).hasFDerivAt)
  have hd (x : X) : fderiv ℝ (fun x => ∏ i ∈ A, S i x) x v =
      ∑ i ∈ A, S i v * ∏ k ∈ A.erase i, S k x := by
    rw [(hf x).fderiv]
    simp [mul_comm]
  have h₁ : Integrable (fun x => fderiv ℝ (fun x => ∏ i ∈ A, S i x) x v * W x) μ := by
    simp only [hd, Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun i _ => (hi (A.erase i)).const_mul _
  have hs (x : X) : (∏ i ∈ A, S i x) * fderiv ℝ W x v =
      -a * ((∏ i ∈ insert j A, S i x) * W x) := by
    rw [hv, Finset.prod_insert hj]
    ring
  have h₂ : Integrable (fun x => (∏ i ∈ A, S i x) * fderiv ℝ W x v) μ := by
    simp only [hs]
    exact (hi _).const_mul _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ (hi A)
    (fun x _ => (hf x).differentiableAt) (fun x _ => hW x)
  simp only [hs, hd, Finset.sum_mul, mul_assoc] at h
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (hi (A.erase i)).const_mul _] at h
  simp only [integral_const_mul] at h
  linear_combination -h

end

/-- A function of finite sets which is reduced by the same coefficients as another one is
proportional to it. -/
theorem unique {φ ψ : Finset κ → ℂ} {γ : κ → κ → ℂ}
    (hφ : ∀ A j, j ∉ A → φ (insert j A) = ∑ i ∈ A, γ j i * φ (A.erase i))
    (hψ : ∀ A j, j ∉ A → ψ (insert j A) = ∑ i ∈ A, γ j i * ψ (A.erase i)) (A : Finset κ) :
    φ A * ψ ∅ = ψ A * φ ∅ := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact mul_comm _ _
    rw [← Finset.insert_erase hj, hφ _ _ (Finset.notMem_erase j A),
      hψ _ _ (Finset.notMem_erase j A), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hc : ((A.erase j).erase i).card < n := by
      rw [Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hj]
      have h := Finset.card_pos.mpr ⟨i, hi⟩
      rw [Finset.card_erase_of_mem hj] at h
      omega
    rw [mul_assoc, ih _ hc _ rfl, mul_assoc]

end HTProof.Moment
