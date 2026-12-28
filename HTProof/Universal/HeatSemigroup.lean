module

public import HTProof.Universal.GraphGauss
public import HTProof.Analysis.ConvolutionChain

/-!
# The heat kernels are a semigroup

Layer U of `SPEC.md`, for statement U6. No field appears here.

The densities `heatRho τ` of the forms `K_τ` of U0(b), divided by their integral `π^H`, are a
semigroup under convolution (`heatRho_convolution`). So the integral of the product of these
densities over the positions of a closed chain of points through the origin is the density at the
origin for the sum of the times (`lintegral_heat_loop`).
-/

@[expose] public section

namespace HTProof

open MeasureTheory

variable {H T : ℕ}

/-- Completing the square, for the Euclidean square on spacetime. -/
theorem Space.esq_sub_div_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : Space H T) :
    Space.esq (y - x) / a + Space.esq x / b =
      Space.esq (x - (b / (a + b)) • y) / (a * b / (a + b)) + Space.esq y / (a + b) := by
  have h1 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
    norm_sub_sq_div_add ha hb (x.1 i) (y.1 i)
  have h2 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
    norm_sub_sq_div_add ha hb (x.2 i) (y.2 i)
  simp only [Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib, ← Finset.sum_div] at h1 h2
  simp only [Space.esq, add_div]
  exact (add_add_add_comm _ _ _ _).trans
    ((congrArg₂ (· + ·) h1 h2).trans (add_add_add_comm _ _ _ _))

/-- The heat kernel as a Gaussian on spacetime. -/
theorem heatRho_eq_exp (τ : ℝ) (x : Space H T) : heatRho τ x =
    Real.pi ^ (-(T : ℝ) / 2) * ((τ ^ H * √τ ^ T)⁻¹ * Real.exp (-(Space.esq x / τ))) := by
  have h : -(Space.esq x / τ) = (∑ a, -τ⁻¹ * ‖x.1 a‖ ^ 2) + ∑ b, -τ⁻¹ * x.2 b ^ 2 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Space.esq]
    ring
  rw [h, Real.exp_add, Real.exp_sum, Real.exp_sum, heatRho, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  ring

theorem heatRho_hol (τ : ℝ) (x : Space H 0) :
    heatRho τ x = (τ ^ H)⁻¹ * Real.exp (-(Space.esq x / τ)) := by
  simp [heatRho_eq_exp]

/-- The product of two heat kernels is one in `x` times one which does not depend on `x`. -/
theorem heatRho_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : Space H T) :
    heatRho a (y - x) * heatRho b x =
      heatRho (a + b) y * heatRho (a * b / (a + b)) (x - (b / (a + b)) • y) := by
  have hs : 0 < a + b := add_pos ha hb
  have h : a ^ H * √a ^ T * (b ^ H * √b ^ T) =
      (a + b) ^ H * √(a + b) ^ T * ((a * b / (a + b)) ^ H * √(a * b / (a + b)) ^ T) := by
    rw [mul_mul_mul_comm, mul_mul_mul_comm ((a + b) ^ H), ← mul_pow, ← mul_pow, ← mul_pow,
      ← mul_pow, ← Real.sqrt_mul ha.le, ← Real.sqrt_mul hs.le, mul_div_cancel₀ _ hs.ne']
  simp only [heatRho_eq_exp]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (_)⁻¹, ← mul_inv, h, ← Real.exp_add, ← neg_add,
    Space.esq_sub_div_add ha hb, neg_add, Real.exp_add, mul_inv]
  ring

/-- **The heat kernels are a semigroup** under convolution. -/
theorem heatRho_convolution (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (y : Space H T) :
    ∫⁻ x, ENNReal.ofReal ((Real.pi ^ H)⁻¹ * heatRho a (y - x)) *
      ENNReal.ofReal ((Real.pi ^ H)⁻¹ * heatRho b x) =
        ENNReal.ofReal ((Real.pi ^ H)⁻¹ * heatRho (a + b) y) := by
  have hc : 0 < a * b / (a + b) := div_pos (mul_pos ha hb) (add_pos ha hb)
  have hn {τ : ℝ} (hτ : 0 < τ) (x : Space H T) : 0 ≤ (Real.pi ^ H)⁻¹ * heatRho τ x :=
    mul_nonneg (by positivity) (heatRho_nonneg τ hτ x)
  have h1 : ∫ x : Space H T, (Real.pi ^ H)⁻¹ * heatRho (a * b / (a + b)) x = 1 := by
    rw [integral_const_mul, integral_heatRho hc, inv_mul_cancel₀ (by positivity)]
  simp only [← ENNReal.ofReal_mul (hn ha _), mul_mul_mul_comm _ (heatRho a _), heatRho_mul ha hb,
    ← mul_mul_mul_comm _ (heatRho (a + b) y), ENNReal.ofReal_mul (hn (add_pos ha hb) _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self
    (fun x : Space H T => ENNReal.ofReal ((Real.pi ^ H)⁻¹ * heatRho (a * b / (a + b)) x)),
    ← ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (h1 ▸ one_ne_zero))
      (.of_forall (hn hc)), h1, ENNReal.ofReal_one, mul_one]

/-- **The integral over a closed chain** through the origin of the product of the heat kernels at
the differences of successive points. -/
theorem lintegral_heat_loop {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : ∀ e, 0 < t e) :
    ∫⁻ x : Fin n → Space H T, ∏ e, ENNReal.ofReal ((Real.pi ^ H)⁻¹ *
      heatRho (t e) ((Fin.snoc x 0 : Fin (n + 1) → Space H T) e -
        (Fin.snoc x 0 : Fin (n + 1) → Space H T) (finRotate (n + 1) e))) =
      ENNReal.ofReal ((Real.pi ^ H)⁻¹ * heatRho (∑ e, t e) (0 : Space H T)) :=
  lintegral_closed_chain
    (k := fun τ (x : Space H T) => ENNReal.ofReal ((Real.pi ^ H)⁻¹ * heatRho τ x))
    (fun τ => by unfold heatRho; fun_prop) heatRho_convolution ht

end HTProof
