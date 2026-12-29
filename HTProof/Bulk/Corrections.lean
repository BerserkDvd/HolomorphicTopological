module

public import HTProof.Bulk.Operations

/-!
# Corrections of a pair of perturbations, and the bracket

Layer D, for statement D5 of `SPEC.md`, section 5. Let `g` be a solution, and let `X` and `Y` be
interactions of the degrees `m` and `n` which are closed for the differential `d`. Let `ξ` and `ζ`
be infinitesimal parameters of the parities `m+1` and `n+1`, written on the right. The perturbation
`X ξ + Y ζ` is corrected by a term `Z ξ ζ` (`PairingData.correctedPair`).

* The coefficient of `ξ ζ` in the vector field is `(-1)^((m+1) n) [X, Y] + d Z`. The master equation
  holds at one scale `L > 0`, for all such `ξ` and `ζ` and after all changes of the parameters, if
  and only if this coefficient is zero (`Solution.master_corrected_iff`).
* So there is a correction `Z` for all parameters if and only if `[X, Y]` is in the image of the
  differential (`Solution.corrected_pair_iff`).
* The bracket of two closed interactions is closed (`Solution.bracket_closed`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.PairingData Quantum FormalFunction
open scoped TensorProduct

variable {ι R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V]
  {H T m n : ℕ} {F : PairingData ι H T} {P : Parameters R} {Q : Parameters V}
  {X Y Z : In F.odd H ⊗[ℂ] R}

namespace Parameters.IsInfinitesimal

/-- The product of two infinitesimal parameters is an infinitesimal parameter. -/
theorem mixed {ξ ζ : V} (hξ : Q.IsInfinitesimal (m+1) ξ)
    (hζ : Q.IsInfinitesimal (n+1) ζ) : Q.IsInfinitesimal (m+n+1+1) (ξ * ζ) :=
  (hξ.mul_right hζ.parity).congr (by rw [show m+1+(n+1) = m+n+1+1 by omega])

end Parameters.IsInfinitesimal

namespace HomologicalField

variable (D : HomologicalField F P)

/-- **The vector field at a corrected pair.** A term `Z ξ ζ` in the coupling changes the vector
field by `(d Z) ξ ζ`, since the products of `ξ ζ` with `ξ` and with `ζ` are zero. -/
theorem value_mixed (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y)
    (hZ : F.HasDegree P (m+n+1) Z) (f : Change P Q) {ξ ζ : V}
    (hξ : Q.IsInfinitesimal (m+1) ξ) (hζ : Q.IsInfinitesimal (n+1) ζ)
    {c c' : F.SpaceAt Q (H+T)}
    (hc : c.val = rightMul _ ξ (f.alg.toLinearMap.lTensor _ X) +
      rightMul _ ζ (f.alg.toLinearMap.lTensor _ Y))
    (hc' : c'.val = c.val + rightMul _ (ξ * ζ) (f.alg.toLinearMap.lTensor _ Z)) :
    (D.value f c').val = (D.value f c).val +
      rightMul _ (ξ * ζ) (f.alg.toLinearMap.lTensor _ (D.differential Z)) := by
  have inc := eval_direction (FormalFunction.over f D.function) (hZ.change f)
    (Deformation.identity Q) (hξ.mixed hζ) (n := c) (n' := c') (by
      change _ = (LinearMap.id : V →ₗ[ℂ] V).lTensor _ c.val +
        rightMul _ _ ((LinearMap.id : V →ₗ[ℂ] V).lTensor _ _)
      rw [LinearMap.lTensor_id_apply, LinearMap.lTensor_id_apply, hc'])
  have step : (D.value f c').val = (D.value f c).val + rightMul _ (ξ * ζ)
      (slope c (FormalFunction.over f D.function) (f.alg.toLinearMap.lTensor _ Z)) :=
    inc.trans (congrArg₂ (· + ·) (LinearMap.lTensor_id_apply _ _ _)
      (congrArg _ (LinearMap.lTensor_id_apply _ _ _)))
  have expansion := eval_two (derivative Z D.function) (n := 0) hX hY f hξ hζ (n' := c) (by
    rw [hc, add_assoc]
    exact (zero_add _).symm.trans (congrArg (· + _) (map_zero (f.alg.toLinearMap.lTensor _)).symm))
  have h1 : ξ * (ξ * ζ) = 0 := by rw [← mul_assoc, hξ.square, zero_mul]
  have h2 : ζ * (ξ * ζ) = 0 := by rw [← mul_assoc, hζ.sandwich]
  rw [step, ← eval_derivative_slope, ← derivative_over, expansion]
  simp only [map_add, rightMul_mul, h1, h2, (hξ.mixed hζ).square, rightMul_zero_param, add_zero]
  rfl

/-- If an interaction of the degree `m` is in the image of the differential, it is the differential
of an interaction of the degree `m+1`. -/
theorem homogeneous_primitive (hX : F.HasDegree P m X)
    (hx : X ∈ LinearMap.range D.differential) :
    ∃ Z, F.HasDegree P (m+1) Z ∧ D.differential Z = X := by
  obtain ⟨z, hz⟩ := hx
  let k := H+T+(m+1)
  have za : F.HasDegree P m (F.parityPart P k z) := parityPart_homogeneous z
  have zb : F.HasDegree P (m+1) (F.parityPart P (k+1) z) :=
    homogeneous.congr (parityPart_homogeneous z) (by simp only [k, Nat.add_assoc])
  refine ⟨_, zb, ?_⟩
  have h := congrArg (F.parityPart P k)
    (((map_add D.differential _ _).symm.trans
      (congrArg D.differential (F.parityPart_add (P := P) (d := k) z))).trans hz)
  have ha := D.differential_degree za
  have hb : F.HasDegree P m (D.differential (F.parityPart P (k+1) z)) :=
    homogeneous.congr (D.differential_degree zb) (neg_one_pow_congr (by
      rw [Nat.even_iff, Nat.even_iff]; omega))
  rw [map_add, homogeneous.part_ne ha (by rw [show H+T+(m+1+1) = k+1 by unfold k; omega, pow_succ, mul_neg_one]),
    zero_add, homogeneous.part hb, homogeneous.part hX] at h
  exact h

end HomologicalField


/-- **The coupling `g + X ξ + Y ζ + Z ξ ζ`**, where `g`, `X`, `Y` and `Z` are mapped to the new
parameters by the change `f`. -/
def Operator.PairingData.correctedPair (G : PairingData ι H T)
    (g : G.SpaceAt P (H+T)) (X Y Z : In G.odd H ⊗[ℂ] R) (f : Change P Q)
    {ξ ζ : V} (hξ : Q.IsInfinitesimal (m+1) ξ) (hζ : Q.IsInfinitesimal (n+1) ζ) :
    G.SpaceAt Q (H+T) :=
  G.pairPerturb g X Y f hξ hζ + G.multiple (hξ.mixed hζ) (f.alg.toLinearMap.lTensor _ Z)

end HTProof.Pairing

namespace HTProof.Bulk.Solution

open HTProof.Pairing Operator Operator.PairingData Quantum
open scoped TensorProduct

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T m n : ℕ} {G : PairingData ι H T}
  {hd : 0 < H+T} {hG : G.fields.Compatible} {P : Parameters R}
  {g : G.SpaceAt (signed H T P) (H+T)} (s : Solution G hd hG P g)
  {X Y Z : In G.odd H ⊗[ℂ] R}
  (hX : G.HasDegree P m X) (hY : G.HasDegree P n Y)
  (dX : G.differential hd hG (P := signed H T P) g X = 0)
  (dY : G.differential hd hG (P := signed H T P) g Y = 0)

include hX hY dX dY

/-- **The master equation for a given correction `Z`.** Let `X` and `Y` be closed interactions of
the degrees `m` and `n`, and let `Z` have the degree `m+n+1`. The corrected pair satisfies the
master equation at one scale `L > 0`, for all infinitesimal parameters `ξ` and `ζ` and after all
changes of the parameters, if and only if `(-1)^((m+1) n) [X, Y] + d Z = 0`. The changes of the
parameters are needed, because in the given algebra all products `ξ ζ` can be zero. -/
theorem master_corrected_iff (hZ : G.HasDegree P (m+n+1) Z) (L : ℝ) (hL : 0 < L) :
    (∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q)
      {ξ ζ : V} (hξ : Q.IsInfinitesimal (m+1) ξ) (hζ : Q.IsInfinitesimal (n+1) ζ),
      Master G hd hG Q (G.correctedPair (P := P) g X Y Z f hξ hζ) L) ↔
    (-1 : ℂ) ^ ((m+1)*n) • s.operations.bracket X Y +
      G.differential hd hG (P := signed H T P) g Z = 0 := by
  let A := (-1 : ℂ) ^ ((m+1)*n) • s.operations.bracket X Y +
    G.differential hd hG (P := signed H T P) g Z
  have test {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q)
      {ξ ζ : V} (hξ : Q.IsInfinitesimal (m+1) ξ) (hζ : Q.IsInfinitesimal (n+1) ζ) :
      Master G hd hG Q (G.correctedPair (P := P) g X Y Z f hξ hζ) L ↔
        rightMul _ (ξ * ζ) (f.alg.toLinearMap.lTensor _ A) = 0 := by
    let c := G.multiple hξ (f.alg.toLinearMap.lTensor _ X) +
      G.multiple hζ (f.alg.toLinearMap.lTensor _ Y)
    let c' := c + G.multiple (hξ.mixed hζ) (f.alg.toLinearMap.lTensor _ Z)
    have hc := congrArg₂ (· + ·) (multiple_val hξ (hX.change f)) (multiple_val hζ (hY.change f))
    have hc' := congrArg (c.val + ·) (multiple_val (hξ.mixed hζ) (hZ.change f))
    let k := signedChange H T f
    have hx : (signed H T Q).IsInfinitesimal (m+1) ξ := ⟨hξ.small, hξ.parity, hξ.square⟩
    have hy : (signed H T Q).IsInfinitesimal (n+1) ζ := ⟨hζ.small, hζ.parity, hζ.square⟩
    have h := s.operations.value_mixed (m := m) (n := n) (X := X) (Y := Y) (Z := Z)
      hX hY hZ k hx hy (c := c) (c' := c') hc hc'
    rw [s.operations.value_pair (m := m) (n := n) (X := X) (Y := Y) hX hY k hx hy (c := c) hc,
      s.unary, dX, dY, map_zero, map_zero, map_zero, zero_add, zero_add] at h
    rw [correctedPair, pairPerturb, add_assoc]
    refine (G.wick_consistency Q _ hG hd L hL).symm.trans ?_
    rw [Subtype.ext_iff, Submodule.coe_zero]
    change (s.operations.value k c').val = 0 ↔ _
    rw [h]
    simp only [A, map_add, map_smul]
    rfl
  constructor
  · intro h
    apply P.infinitesimal_cancel_two (m+1) (n+1)
    intro V _ _ Q f ξ ζ hξ hζ
    rw [map_zero, map_zero]
    exact (test f hξ hζ).mp (h f hξ hζ)
  · intro h V _ _ Q f ξ ζ hξ hζ
    apply (test f hξ hζ).mpr
    change A = 0 at h
    rw [h, map_zero, map_zero]


/-- The bracket of two closed interactions is closed. -/
theorem bracket_closed :
    G.differential hd hG (P := signed H T P) g (s.operations.bracket X Y) = 0 := by
  rw [s.derivation hX hY, dX, dY, map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-- **The class of the bracket is the obstruction to a correction.** Let `X` and `Y` be closed
interactions of the degrees `m` and `n`. There is an interaction `Z` of the degree `m+n+1` such that
the corrected pair satisfies the master equation at the scale `L`, for all infinitesimal parameters
and after all changes of the parameters, if and only if `[X, Y]` is in the image of the
differential. -/
theorem corrected_pair_iff (L : ℝ) (hL : 0 < L) :
    (∃ Z, G.HasDegree P (m+n+1) Z ∧
      ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q)
        {ξ ζ : V} (hξ : Q.IsInfinitesimal (m+1) ξ) (hζ : Q.IsInfinitesimal (n+1) ζ),
        Master G hd hG Q (G.correctedPair (P := P) g X Y Z f hξ hζ) L) ↔
    s.operations.bracket X Y ∈ LinearMap.range (G.differential hd hG (P := signed H T P) g) := by
  let a := (-1 : ℂ) ^ ((m+1)*n)
  have ha : a * a = 1 := by unfold a; rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  constructor
  · rintro ⟨Z, hZ, h⟩
    have hz := (s.master_corrected_iff hX hY dX dY hZ L hL).mp h
    refine ⟨(-a) • Z, ?_⟩
    rw [map_smul, eq_neg_of_add_eq_zero_right hz, smul_neg, smul_smul, neg_mul, ha,
      neg_one_smul, neg_neg]
  · intro h
    rw [← s.unary] at h
    obtain ⟨z, hz, hdZ⟩ := s.operations.homogeneous_primitive (s.operations.bracket_degree hX hY) h
    refine ⟨(-a) • z, homogeneous.smul hz _, ?_⟩
    apply (s.master_corrected_iff hX hY dX dY (homogeneous.smul hz _) L hL).mpr
    rw [← s.unary, map_smul, hdZ, ← neg_one_mul a, mul_smul, neg_one_smul, add_neg_cancel]

end HTProof.Bulk.Solution
end
