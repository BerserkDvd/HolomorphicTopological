module

public import HTProof.Fields.Solutions.HomologicalIdentities

/-!
# Testing the bracket of a homological vector field with a pair of perturbations

Layer F, for statement D5 of `SPEC.md`. Let `D` be a homological vector field on the formal
space of the couplings. Take the *uncorrected* sum `X ξ + Y ζ` of two homogeneous perturbations with
infinitesimal parameters `ξ` and `ζ`, over all changes of the parameters. The vector field vanishes
at all these sums if and only if `X` and `Y` are closed and their bracket is zero
(`HomologicalField.pair_iff`): the linear terms detect the two differentials, and the mixed term
detects the bracket. For a fixed pair of parameters one only obtains the bracket multiplied by
`ξ ζ`, which can be zero for a bracket which is not zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Quantum

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- The parameter zero is infinitesimal. -/
theorem zero_infinitesimal (P : Parameters R) (m : ℕ) : P.IsInfinitesimal m 0 :=
  ⟨P.ideal.zero_mem, by rw [map_zero, smul_zero], zero_mul _⟩

/-- **All three coefficients of a polynomial in two infinitesimal parameters are detected** by the
values over all changes of the parameters. The proof adjoins new parameters of the given parities.
-/
theorem detect_pair {M : Type} [AddCommGroup M] [Module ℂ M]
    (P : Parameters R) (m n : ℕ) (s : ℂ) (hs : s ≠ 0) (A B C : M ⊗[ℂ] R) :
    (∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q) {ξ ζ : V},
      Q.IsInfinitesimal m ξ → Q.IsInfinitesimal n ζ →
        rightMul _ ξ (f.alg.toLinearMap.lTensor _ A) +
          rightMul _ ζ (f.alg.toLinearMap.lTensor _ B) +
            s • rightMul _ (ξ * ζ) (f.alg.toLinearMap.lTensor _ C) = 0) ↔
      A = 0 ∧ B = 0 ∧ C = 0 := by
  constructor
  · intro h
    have ha : A = 0 := by
      apply P.infinitesimal_cancel m
      intro V _ _ Q f ξ hξ
      simpa only [mul_zero, rightMul_zero_param, smul_zero, add_zero, map_zero] using
        h f hξ (zero_infinitesimal Q n)
    have hb : B = 0 := by
      apply P.infinitesimal_cancel n
      intro V _ _ Q f ζ hζ
      simpa only [zero_mul, rightMul_zero_param, smul_zero, zero_add, add_zero, map_zero] using
        h f (zero_infinitesimal Q m) hζ
    refine ⟨ha, hb, P.infinitesimal_cancel m ?_⟩
    intro V _ _ Q f ξ hξ
    apply Q.infinitesimal_cancel n
    intro W _ _ S k ζ hζ
    have hc := h (Deformation.compose f k) (hξ.change k) hζ
    simp only [ha, hb, map_zero, zero_add, smul_eq_zero, or_iff_right hs, f.compose_tensor] at hc
    simp only [k.rightMul_change, rightMul_mul, hc, map_zero]
  · rintro ⟨rfl, rfl, rfl⟩ V _ _ Q f ξ ζ _ _
    simp only [map_zero, smul_zero, add_zero]

namespace HomologicalField

open Operator.PairingData

variable {ν : Type} {H T : ℕ} {F : PairingData ν H T} {P : Parameters R} (D : HomologicalField F P)
  {m n : ℕ} {X Y : In F.odd H ⊗[ℂ] R}

/-- **The bracket is the obstruction to a pair of perturbations.** Let `X` and `Y` have the degrees
`m` and `n`. The vector field is zero at `X ξ + Y ζ` for all infinitesimal parameters `ξ` and `ζ` of
the parities `m + 1` and `n + 1`, over all changes of the parameters, if and only if `X` and `Y` are
closed and their bracket is zero. -/
theorem pair_iff (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y) :
    (∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q) {ξ ζ : V}
      (hξ : Q.IsInfinitesimal (m+1) ξ) (hζ : Q.IsInfinitesimal (n+1) ζ),
      D.value f (F.multiple hξ (f.alg.toLinearMap.lTensor _ X) +
        F.multiple hζ (f.alg.toLinearMap.lTensor _ Y)) = 0) ↔
      D.differential X = 0 ∧ D.differential Y = 0 ∧ D.bracket X Y = 0 := by
  refine Iff.trans ?_ (detect_pair P (m+1) (n+1) ((-1 : ℂ) ^ ((m+1)*n))
    (pow_ne_zero _ (by norm_num)) _ _ _)
  refine forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Q => forall_congr' fun f => forall_congr' fun ξ =>
    forall_congr' fun ζ => forall_congr' fun hξ => forall_congr' fun hζ => ?_
  rw [Subtype.ext_iff, Submodule.coe_zero, D.value_pair hX hY f hξ hζ
    (congrArg₂ (· + ·) (multiple_val hξ (hX.change f)) (multiple_val hζ (hY.change f)))]

end HomologicalField

end HTProof.Pairing
end
