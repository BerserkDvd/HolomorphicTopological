module

public import HTProof.Strings.Series

/-!
# The genus expansion in cyclic words

For section 8 of `SPEC.md`. A sum `𝓕 = ∑ ħ^(2γ) 𝓕_γ` over the genus is a power series in `ħ²` whose
coefficients are in the algebra `𝒪 = Series odd` of the power series in cyclic words. This algebra
`𝒪[[ħ²]]` is `PowerSeries (Series odd)`, and its variable is `ħ²`. The operator `V + ħ² Δ` on it is
`Genus.operator κ`.

* `Genus.eq_of_value`: an element of `𝒪[[ħ²]]` is determined by its values for all sizes of the
  matrices, where `ħ` is a variable. So the values for all sizes also determine the terms of the
  genus expansion.
* `Genus.value_operator`: for every size `V + ħ² Δ` is the operator
  `(ħ/2) ∑ κ i j tr(∂_{a^i} ∂_{a^j})`.
* `Genus.operator_sq`: the square of `V + ħ² Δ` is zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings.Genus

open DoubleSeries (term h ext_term)
open PowerSeries (coeff X C)

variable {I : Type} {odd : I → Bool}

section Value

variable (n : Type) [Fintype n]

/-- The value of an element of `𝒪[[ħ²]]` for matrices of size `n`, a power series in `ħ` and in the
entries of the matrices. -/
def value : PowerSeries (Series odd) →ₐ[ℂ] DoubleSeries (Entries odd n) :=
  (squareVar ℂ).comp (PowerSeries.mapAlgHom (Series.value n))

theorem value_C (x : Series odd) : value n (C x) = Series.value n x := by
  rw [value, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.map_C]
  exact squareSum_C _

theorem value_X_mul (F : PowerSeries (Series odd)) : value n (X * F) = h ^ 2 * value n F := by
  rw [value, AlgHom.comp_apply, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply,
    PowerSeries.mapAlgHom_apply, map_mul, PowerSeries.map_X, squareVar_X_mul]
  rfl

/-- In the value the term of genus `γ` with `e` words has the power `2 γ + e` of `ħ`. -/
theorem term_value (F : PowerSeries (Series odd)) (k r : ℕ) : term k r (value n F) =
    Strings.value odd n 1 (∑ γ ∈ (Finset.range (k + 1)).filter (2 * · ≤ k),
      term (k - 2 * γ) r (coeff γ F).1) := by
  rw [DoubleSeries.term_apply, value, AlgHom.comp_apply, coeff_squareVar, map_sum, map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ _ => ?_
  split
  · rw [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
    exact Series.term_value n _ _ _
  · exact map_zero _

end Value

variable [Fintype I]

/-- **An element of `𝒪[[ħ²]]` is determined by its values for the matrices of
all sizes.** -/
theorem eq_of_value {F G : PowerSeries (Series odd)}
    (H : ∀ n : ℕ, value (Fin n) F = value (Fin n) G) : F = G := by
  suffices key : ∀ F : PowerSeries (Series odd), (∀ n : ℕ, value (Fin n) F = 0) → F = 0 from
    sub_eq_zero.mp (key _ fun n => by rw [map_sub, H, sub_self])
  clear H F G
  intro F H
  have h₁ (k r : ℕ) : ∑ γ ∈ (Finset.range (k + 1)).filter (2 * · ≤ k),
      term (k - 2 * γ) r (coeff γ F).1 = 0 :=
    Strings.eq_of_value (ħ := 1) one_ne_zero fun n => by
      rw [← term_value, H, map_zero, map_zero]
  refine PowerSeries.ext fun γ => Series.ext_terms fun e r => ?_
  have h₂ := eq_zero_of_sum_parts (e := fun γ' => e + 2 * γ - 2 * γ') (r := fun _ => r)
    (fun a ha b hb hab => by
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb hab
      omega)
    (fun γ' _ => (coeff γ' F).2 (e + 2 * γ - 2 * γ') r) (h₁ (e + 2 * γ) r) γ
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
  rw [Nat.add_sub_cancel] at h₂
  rw [h₂, map_zero]
  exact (map_zero (term e r)).symm

/-- The case of one power series in cyclic words. -/
theorem _root_.HTProof.Strings.Series.eq_of_value {x y : Series odd}
    (H : ∀ n : ℕ, Series.value (Fin n) x = Series.value (Fin n) y) : x = y :=
  PowerSeries.C_injective (Genus.eq_of_value fun n => by rw [value_C, value_C, H])

variable (κ : Kernel odd)

/-- The operator `V + ħ² Δ` on `𝒪[[ħ²]]`. -/
def operator : PowerSeries (Series odd) →ₗ[ℂ] PowerSeries (Series odd) :=
  coeffMap (Series.splitting κ) + LinearMap.mulLeft ℂ X ∘ₗ coeffMap (Series.joining κ)

omit [Fintype I] in
theorem operator_apply (F : PowerSeries (Series odd)) : operator κ F =
    coeffMap (Series.splitting κ) F + X * coeffMap (Series.joining κ) F := rfl

omit [Fintype I] in
/-- The term of genus `γ + 1`. The operator `Δ` raises the genus by one. -/
theorem coeff_operator (F : PowerSeries (Series odd)) (γ : ℕ) : coeff (γ + 1) (operator κ F) =
    Series.splitting κ (coeff (γ + 1) F) + Series.joining κ (coeff γ F) := by
  rw [operator_apply, map_add, coeff_coeffMap, PowerSeries.coeff_succ_X_mul, coeff_coeffMap]

omit [Fintype I] in
/-- The term of genus zero. -/
theorem coeff_zero_operator (F : PowerSeries (Series odd)) :
    coeff 0 (operator κ F) = Series.splitting κ (coeff 0 F) := by
  rw [operator_apply, map_add, coeff_coeffMap, PowerSeries.coeff_zero_X_mul, add_zero]

/-- **For matrices of every size `V + ħ² Δ` is the operator
`(ħ/2) ∑ κ i j tr(∂_{a^i} ∂_{a^j})`.** -/
theorem value_operator (n : Type) [Fintype n] (F : PowerSeries (Series odd)) :
    value n (operator κ F) = h * Series.contraction κ n (value n F) := by
  refine sub_eq_zero.mp (series_eq_zero (E := fun F => value n (operator κ F) -
    h * Series.contraction κ n (value n F)) 1 (fun F G => ?_) (fun F => ?_) (fun x => ?_) F)
  · simp only [map_add, mul_add]
    abel
  · have h₁ : operator κ (X * F) = X * operator κ F := by
      rw [operator_apply, operator_apply, coeffMap_X_mul, coeffMap_X_mul, mul_add]
    have h₂ (f : DoubleSeries (Entries odd n)) :
        h * (h ^ 2 * f) = h ^ 2 * (h * f) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_succ]
    have h₃ : Series.contraction κ n (h ^ 2 * value n F) =
        h ^ 2 * Series.contraction κ n (value n F) := by
      rw [pow_two, mul_assoc, Series.contraction_h, Series.contraction_h, ← mul_assoc]
    rw [h₁, value_X_mul, value_X_mul, h₃, h₂, ← mul_sub]
    rfl
  · rw [operator_apply, coeffMap_C, coeffMap_C, map_add, value_X_mul, value_C, value_C, value_C,
      Series.value_operator, sub_self]

/-- **The square of `V + ħ² Δ` is zero.** -/
theorem operator_sq (F : PowerSeries (Series odd)) : operator κ (operator κ F) = 0 :=
  eq_of_value fun n => by
    rw [value_operator, value_operator, Series.contraction_h, Series.contraction_sq, mul_zero,
      mul_zero, map_zero]

end HTProof.Strings.Genus
end
