module

public import HTProof.Analysis.EnvelopedProduct
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Functions which grow slower than every exponential of an energy

Layer A, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `p ≥ 0` be a function, for
example the square of a distance. A smooth function `f` satisfies `Slow p f` if for every `c > 0`
each of its derivatives is bounded by a constant times `e^(c p)`.

* Constants, and linear functions `L` with `|L x|² ≤ K p(x)`, have this property (`Slow.constant`,
  `Slow.linear`), and so have sums and products of such functions (`Slow.add`, `Slow.sum`,
  `Slow.mul`).
* If `f` has this property, every derivative of `e^f` is bounded by a constant times
  `|e^f| e^(c p)`, for every `c > 0` (`Slow.exp`).

So such a factor changes a Gaussian bound `e^(-a p)` only by an arbitrarily small part of `a`.
-/

@[expose] public section
noncomputable section
namespace HTProof
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p q : E → ℝ} {f g : E → ℂ}

/-- The bounding function of the derivatives can be replaced by a larger one. -/
theorem Enveloped.weaken (hf : Enveloped p f) (hp : ∀ x, 0 ≤ p x)
    (h : ∀ x, p x ≤ q x) : Enveloped q f := by
  refine ⟨hf.1,fun k => ?_⟩
  obtain ⟨C,hc⟩ := hf.2 k
  exact ⟨|C|,fun x => (hc x).trans (mul_le_mul (le_abs_self _) (h x) (hp x) (abs_nonneg _))⟩

/-- **The function `f` grows slower than every exponential of `p`**: for every `c > 0` it is smooth
with all derivatives bounded by constants times `e^(c p)`. -/
def Slow (p : E → ℝ) (f : E → ℂ) :=
  ∀ c : ℝ, 0 < c → Enveloped (fun x => Real.exp (c * p x)) f

namespace Slow

/-- The sum of two slowly growing functions grows slowly. -/
theorem add (hf : Slow p f) (hg : Slow p g) :
    Slow p (fun x => f x + g x) := fun c hc => (hf c hc).add (hg c hc)

/-- A constant multiple of a slowly growing function grows slowly. -/
theorem const_mul (hf : Slow p f) (z : ℂ) :
    Slow p (fun x => z * f x) := fun c hc => (hf c hc).const_mul z

/-- The product of two slowly growing functions grows slowly. -/
theorem mul (hf : Slow p f) (hg : Slow p g) : Slow p (fun x => f x * g x) := by
  intro c hc
  refine ((hf _ (half_pos hc)).mul (hg _ (half_pos hc))).weaken
    (fun _ => by positivity) (fun x => ?_)
  rw [← Real.exp_add,← add_mul,add_halves]

/-- A finite sum of slowly growing functions grows slowly. -/
theorem sum {α : Type} (s : Finset α) (F : α → E → ℂ) (h : ∀ i ∈ s, Slow p (F i)) :
    Slow p (fun x => ∑ i ∈ s, F i x) :=
  fun c hc => Enveloped.sum _ _ fun i hi => h i hi c hc

/-- A constant function grows slowly, if `p ≥ 0`. -/
theorem constant (hp : ∀ x, 0 ≤ p x) (z : ℂ) : Slow p (fun _ => z) := by
  intro c hc
  refine ⟨contDiff_const,fun k => ?_⟩
  cases k with
  | zero =>
    refine ⟨‖z‖,fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hc.le (hp x)))
  | succ k => exact ⟨0,fun x => by simp [iteratedFDeriv_succ_const]⟩

/-- A linear function with `|L x|² ≤ K p(x)` grows slowly. -/
theorem linear (hp : ∀ x, 0 ≤ p x) (L : E →L[ℝ] ℂ) {K : ℝ} (hk : 0 < K)
    (h : ∀ x, ‖L x‖^2 ≤ K * p x) : Slow p L := by
  intro c hc
  refine ⟨L.contDiff,fun k => ?_⟩
  cases k with
  | zero =>
    refine ⟨K/c + 1,fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have hx := hp x
    calc
      _ ≤ K * p x + 1 := by nlinarith [h x,sq_nonneg (‖L x‖-1)]
      _ ≤ (K/c + 1) * (c*p x + 1) := by
        rw [add_mul,mul_add,← mul_assoc,div_mul_cancel₀ _ hc.ne']
        nlinarith [show 0 < K/c by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  | succ k =>
    have he : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
    refine ⟨‖L‖,fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,he]
    refine le_trans ?_ (le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hc.le (hp x))))
    cases k <;> simp [iteratedFDeriv_succ_const]

/-- All derivatives of the complex exponential function are bounded by its absolute value. -/
theorem exp_deriv (z : ℂ) (n : ℕ) : ‖iteratedFDeriv ℝ n Complex.exp z‖ ≤ ‖Complex.exp z‖ := by
  induction n with
  | zero => exact (norm_iteratedFDeriv_zero ..).le
  | succ n ih =>
    let L := ContinuousLinearMap.mul ℝ ℂ
    have h : fderiv ℝ Complex.exp = L ∘ Complex.exp := by
      funext x
      rw [((Complex.hasDerivAt_exp x).hasFDerivAt.restrictScalars ℝ).fderiv]
      ext y
      exact mul_comm _ _
    rw [← norm_iteratedFDeriv_fderiv,h]
    have hd : ContDiff ℝ (⊤ : ℕ∞) Complex.exp := Complex.contDiff_exp
    exact (L.norm_iteratedFDeriv_comp_left hd.contDiffAt (by exact_mod_cast le_top)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)).trans ih)

/-- **The exponential of a slowly growing function `f`**, for `p ≥ 0`: every derivative of `e^f` is
bounded by a constant times `|e^f| e^(c p)`, for every `c > 0`. -/
theorem exp (hp : ∀ x, 0 ≤ p x) (hf : Slow p f) {c : ℝ} (hc : 0 < c) :
    Enveloped (fun x => ‖Complex.exp (f x)‖ * Real.exp (c * p x)) (Complex.exp ∘ f) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) Complex.exp := Complex.contDiff_exp
  refine ⟨hd.comp (hf c hc).1,fun n => ?_⟩
  let δ : ℝ := c / (n+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hε : n * δ ≤ c := by
    have he : (n+1 : ℝ) * δ = c := mul_div_cancel₀ c (by positivity)
    linarith
  choose C hC using (hf δ hδ).2
  let B := ∑ i ∈ Finset.range (n+1), |C i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(n.factorial : ℝ) * (B+1)^n,fun x => ?_⟩
  have hD (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i f x‖ ≤ ((B+1)*Real.exp (δ*p x))^i := by
    have hb : |C i| ≤ B := Finset.single_le_sum (f := fun j => |C j|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
    refine (hC i x).trans ((mul_le_mul_of_nonneg_right
      (show C i ≤ B+1 by linarith [le_abs_self (C i)]) (Real.exp_pos _).le).trans ?_)
    exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
      (Real.one_le_exp (mul_nonneg hδ.le (hp x)))) (by omega)
  refine (norm_iteratedFDeriv_comp_le hd (hf δ hδ).1 (by exact_mod_cast le_top) x
    (fun i _ => exp_deriv _ i) hD).trans ?_
  rw [mul_pow,← Real.exp_nat_mul,← mul_assoc (n : ℝ)]
  have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hε (hp x))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
    (pow_nonneg (by linarith : 0 ≤ B+1) n))
    (mul_nonneg (Nat.cast_nonneg n.factorial) (norm_nonneg (Complex.exp (f x))))).trans_eq (by ring)

end Slow
end HTProof
end
