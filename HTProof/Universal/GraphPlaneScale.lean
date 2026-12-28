module

public import HTProof.Universal.GraphSplitScale
public import HTProof.Universal.GraphSplitOperators
public import HTProof.Universal.GraphTestTerms

/-!
# Exact cancellation of the powers of the inner scale

Layer U, statement U7. Work at any positive inner and
outer times on a split graph. For each time coefficient K, the pullback
acts by the scale to the number of inner time differentials in K.
All negative powers coming from the slots cancel before taking a limit.
-/

@[expose] public section

namespace HTProof.Graph.Split

open Complex MeasureTheory Filter Topology

variable {n M s r a b H T : ℕ} {G : Graph (n + 1) M} (S : G.Split s r a b)

theorem slotW_cancel (D : Finset (Slot M H T)) {ε : ℝ} (he : 0 < ε)
    (u : Fin a → ℝ) (τ : Fin b → ℝ) :
    (∏ i, S.slotW D (ε : ℂ) i) * slotWeight D (S.mergeT (ε ^ 2 • u) τ) =
      slotWeight D (S.mergeT u τ) := by
  unfold slotWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨e,c⟩ := i
  have he' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  obtain ⟨i | j,rfl⟩ := S.edge.symm.surjective e
  · cases c <;>
      simp only [slotW, mergeT, Equiv.apply_symm_apply, Sum.elim_inl, slotScale, slotNum, epow,
        Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
        Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq he.le, Complex.ofReal_inv,
        Complex.ofReal_mul, Complex.ofReal_pow] <;>
      split_ifs <;> field_simp
  · cases c <;> simp [slotW, slotScale, slotNum, mergeT]

theorem rescaled_slot (K : Finset (Fin M)) (D : Finset (Slot M H T))
    {ε : ℝ} (he : 0 < ε) (u : Fin a → ℝ) (τ : Fin b → ℝ) (Y Z : ℂ) :
    ((ε : ℂ) ^ 2) ^ (S.inK K).card *
      ((G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n M H T) D *
        slotWeight D (S.mergeT (ε ^ 2 • u) τ)) * (Y * Z)) =
      (S.blowConst K D ε * slotWeight D (S.mergeT u τ)) *
        (Y * (((ε ^ ((2 * H + T) * s) : ℝ) : ℂ)⁻¹ * Z)) := by
  have he' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  have h := S.blowScale_mul_slotConst K D ε
  rw [← pow_mul, ← pow_add, ← pow_mul] at h
  rw [← S.slotW_cancel D he u τ, Complex.ofReal_pow]
  apply mul_left_cancel₀ (pow_ne_zero ((2 * H + T) * s) he')
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, h]
  field_simp

end HTProof.Graph.Split
