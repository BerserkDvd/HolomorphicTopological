module

public import BulkExamples.Holomorphic
public import HTProof.Examples.CouplingParameter
public import HTProof.Fields.SquareZeroLifts
public import HTProof.Fields.EtaLastOrder
public import HTProof.Fields.LoopOrder

/-!
# Corrections to a bulk coupling

The residual at the signed loop parameter controls the existence of
a lift satisfying the heat master equation. In the last nonzero ideal
power the residual cannot change. This tests a whole set of couplings
with the same lower orders, including corrections by other densities.
-/

@[expose] public section
noncomputable section
namespace BulkExamples

open HTProof.Pairing Operator Examples

section
variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}
  (G : PairingData ι H T) (hd : 0 < H + T) (hG : G.fields.Compatible)
  (P : Parameters R) (g : G.SpaceAt (signed H T P) (H + T))

open scoped TensorProduct

/-- At finite precision the full graph test reduces to the ordered sum
of single contractions, with all Koszul signs of the presentation. -/
theorem master_iff_single {q : ℕ} (hh : P.hbar ∈ P.ideal^q)
    (hn : P.ideal ^ PairingData.loopOrder H T q = ⊥) (X : G.Presentation P (H+T) g)
    (L : ℝ) (hL : 0 < L) :
    Master G hd hG P g L ↔
      ∑ e : Fin 2 → X.Index, G.single (X.word ∘ e) ⊗ₜ[ℂ]
        Koszul.collect (JetWord.degree G.odd ∘ X.word ∘ e)
          (X.parity ∘ e) (X.coeff ∘ e) Finset.univ = 0 := by
  unfold Master
  rw [← G.wick_consistency P g hG hd L hL, Subtype.ext_iff,
    G.eta_loop_cutoff hd hG P g hh hn _ X, Submodule.coe_zero, smul_eq_zero]
  exact or_iff_right (by norm_num)

/-- Testing all fields at one scale detects whether the obstruction
vanishes. The same correction gives the solution at every scale. -/
theorem correction_iff (J : Infinitesimals (signed H T P)) (e : G.Direction J (H + T + 1))
    (he : (G.eta hd hG (signed H T P) g).val = e.val) (L : ℝ) (hL : 0 < L) :
    G.liftObstruction hd hG g J e = 0 ↔
      ∃ x : G.Direction J (H + T), Master G hd hG P (G.perturb (P := signed H T P) g J x) L := by
  rw [G.liftObstruction_eq_zero_iff hd hG g J e he]
  exact exists_congr fun x => G.wick_consistency P (G.perturb (P := signed H T P) g J x) hG hd L hL

/-- Corrections in the last ideal power leave the one-scale test unchanged. -/
theorem master_last_order {k : ℕ} (hk : 0 < k) (hn : P.ideal ^ (k + 1) = ⊥)
    (g' : G.SpaceAt P (H + T))
    (h : g'.val - g.val ∈ couplings P.parity G.odd H (P.ideal ^ k) (H + T))
    (L : ℝ) (hL : 0 < L) :
    Master G hd hG P g' L ↔ Master G hd hG P g L := by
  unfold Master
  rw [← G.wick_consistency P _ hG hd L hL, ← G.wick_consistency P _ hG hd L hL,
    G.eta_eq_of_last_order hd hG (P := signed H T P) g hk hn g' h]

end

open scoped TensorProduct

/-- Even arbitrary quadratic corrections cannot repair a failed classical
test when at least two topological directions suppress all loops. -/
theorem family_iff_corrected {ι : Type} [Fintype ι] {H T : ℕ} {G : PairingData ι H T}
    {F : Alg G.odd H} (hT : 2 ≤ T) (hd : 0 < H + T) (hG : G.fields.Compatible)
    (hF : Homogeneous G.odd (H + T) F) (L : ℝ) (hL : 0 < L) :
    let P := Parameters.truncated 3
    let g := G.coupling P hF (Parameters.coupling_mem 3) rfl
    ∀ g' : G.SpaceAt P (H + T),
      g'.val - g.val ∈ couplings P.parity G.odd H (P.ideal ^ 2) (H + T) →
      (Family G F ↔ Master G hd hG P g' L) := by
  intro P g g' h
  exact (family_iff_truncated hT hd hG hF L hL).trans
    (master_last_order G hd hG P g (k := 2) (by decide) P.nil g' h L hL).symm

/-- The master test can miss a nonzero charge sum precisely when
the coefficient algebra kills the first loop monomial. -/
theorem holomorphic_visibility {β : Type} [Fintype β] {H : ℕ} (hH : 0 < H)
    (s : β → Bool) (q : β → ℂ) {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)
    {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r) (L : ℝ) (hL : 0 < L) :
    let G := Abelian.free H s
    Master G hH (cotangent_compatible H 0 _) P
      (G.coupling P (Abelian.density_parity s hH q) hr he) L ↔
      P.hbar * r ^ (H+1) = 0 ∨ ∑ i, (-1) ^ (s i).toNat * q i ^ (H+1) = 0 := by
  intro G
  by_cases h : P.hbar * r ^ (H+1) = 0
  · refine iff_of_true ?_ (Or.inl h)
    apply (G.wick_consistency P _ (cotangent_compatible H 0 _) hH L hL).mp
    apply Subtype.ext
    refine (abelian_eta_eq hH s q (signed H 0 P) hr he).trans ?_
    change _ ⊗ₜ[ℂ] ((PairingData.loopSign (H+0) • P.hbar) * _) = 0
    rw [smul_mul_assoc, h, smul_zero, TensorProduct.tmul_zero]
  · rw [or_iff_right h]
    exact holomorphic_test hH s q P hr he h L hL

/-- At every truncation, a failing charge test is detected precisely
when the first loop monomial survives. This realizes the H+2 bound. -/
theorem holomorphic_at_order {β : Type} [Fintype β] {H : ℕ} (hH : 0 < H)
    (s : β → Bool) (q : β → ℂ) (N : ℕ) (L : ℝ) (hL : 0 < L) :
    let G := Abelian.free H s
    let P := Parameters.truncated N
    Master G hH (cotangent_compatible H 0 _) P
      (G.coupling P (Abelian.density_parity s hH q) (Parameters.coupling_mem N) rfl) L ↔
      N ≤ H + 2 ∨ ∑ i, (-1) ^ (s i).toNat * q i ^ (H + 1) = 0 := by
  intro G P
  have invisible : P.hbar * Parameters.coupling N ^ (H + 1) = 0 ↔ N ≤ H + 2 := by
    change Ideal.Quotient.mk _ (MvPolynomial.X 1) * Ideal.Quotient.mk _ (MvPolynomial.X 0) ^ _ = 0 ↔ _
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero, map_add,
      Finsupp.degree_single, Finsupp.degree_single]
    omega
  exact (holomorphic_visibility hH s q P (Parameters.coupling_mem N) rfl L hL).trans
    (or_congr_left invisible)

/-- With scalar loop parameter 1 only the coupling contributes to the order. -/
theorem holomorphic_oneParameter {β : Type} [Fintype β] {H : ℕ} (hH : 0 < H)
    (s : β → Bool) (q : β → ℂ) (N : ℕ) (L : ℝ) (hL : 0 < L) :
    let G := Abelian.free H s
    let P := Parameters.oneParameter N 1
    Master G hH (cotangent_compatible H 0 _) P
      (G.coupling P (Abelian.density_parity s hH q) (Parameters.parameter_mem N 1) rfl) L ↔
      N ≤ H + 1 ∨ ∑ i, (-1) ^ (s i).toNat * q i ^ (H + 1) = 0 := by
  intro G P
  have invisible : P.hbar * Parameters.parameter N ^ (H + 1) = 0 ↔ N ≤ H + 1 := by
    change algebraMap ℂ (HTProof.Truncation N) (1 : ℂ) * _ = 0 ↔ _
    rw [map_one, one_mul]
    exact ⟨fun h => le_of_not_gt fun lt => Parameters.parameter_ne_zero lt h,
      fun h => pow_eq_zero_of_le h (Parameters.parameter_pow N)⟩
  exact (holomorphic_visibility hH s q P (Parameters.parameter_mem N 1) rfl L hL).trans
    (or_congr_left invisible)

/-- Sharp uniform threshold among one-variable tests with ℏ = 1.
One even field of charge one witnesses failure at every smaller truncation. -/
theorem holomorphic_oneParameter_iff {H : ℕ} (hH : 0 < H) (N : ℕ) (L : ℝ) (hL : 0 < L) :
    (∀ {β : Type} [Fintype β] (s : β → Bool) (q : β → ℂ),
      let G := Abelian.free H s
      let P := Parameters.oneParameter N 1
      Family G (Abelian.density H s q) ↔ Master G hH (cotangent_compatible H 0 _) P
        (G.coupling P (Abelian.density_parity s hH q) (Parameters.parameter_mem N 1) rfl) L) ↔
    H + 2 ≤ N := by
  constructor
  · intro h
    by_contra! lt
    let s := fun _ : Unit => false
    let q := fun _ : Unit => (1 : ℂ)
    exact anomalous hH false one_ne_zero ((h s q).mpr
      ((holomorphic_oneParameter hH s q N L hL).mpr (Or.inl (by omega))))
  · intro large β _ s q
    exact (holomorphic_iff hH s q).trans
      ((holomorphic_oneParameter hH s q N L hL).trans (or_iff_right (by omega))).symm

/-- The first holomorphic loop anomaly survives every correction of
order H+2, its own total order in the two parameters r and ℏ. -/
theorem holomorphic_corrected {β : Type} [Fintype β] {H : ℕ} (hH : 0 < H)
    (s : β → Bool) (q : β → ℂ) (L : ℝ) (hL : 0 < L) :
    let G := Abelian.free H s
    let P := Parameters.truncated (H + 3)
    let g := G.coupling P (Abelian.density_parity s hH q) (Parameters.coupling_mem (H + 3)) rfl
    ∀ g' : G.SpaceAt P H,
      g'.val - g.val ∈ couplings P.parity G.odd H (P.ideal ^ (H + 2)) H →
      (Master G hH (cotangent_compatible H 0 _) P g' L ↔
        ∑ i, (-1) ^ (s i).toNat * q i ^ (H + 1) = 0) := by
  intro G P g g' h
  exact (master_last_order G hH (cotangent_compatible H 0 _) P g (k := H + 2)
    (by omega) P.nil g' h L hL).trans
    (holomorphic_test hH s q P (Parameters.coupling_mem (H + 3)) rfl
      (HolomorphicGauge.parameter_ne_zero H) L hL)

/-- The quadratic charge mismatch is detectable at every positive scale,
even after adding arbitrary cubic-order interactions. -/
theorem quartic_no_correction (L : ℝ) (hL : 0 < L) :
    let G := Abelian.free 1 quarticParity
    let P := Parameters.truncated 4
    let g := G.coupling P (Abelian.density_parity quarticParity one_pos quarticCharges)
      (Parameters.coupling_mem 4) rfl
    ∀ g' : G.SpaceAt P 1,
      g'.val - g.val ∈ couplings P.parity G.odd 1 (P.ideal ^ 3) 1 →
      ¬ Master G one_pos (cotangent_compatible 1 0 _) P g' L := by
  intro G P g g' h test
  apply quartic_fails_in_one L hL
  exact (master_last_order G one_pos (cotangent_compatible 1 0 _) P g (k := 3)
    (by decide) P.nil g' h L hL).mp test

end BulkExamples
