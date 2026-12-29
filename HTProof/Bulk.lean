module

public import HTProof.Bulk.Corrections
public import HTProof.Examples.Consistency

/-!
# Bulk HT theories

Layer D, for statements D1 to D5 of `SPEC.md`, section 5. The theorems about bulk HT theories are
available with `import HTProof.Bulk`. The free theory is `G : PairingData ι H T`, and `g` is a
coupling with coefficients in the parameters `P`. If `hg` is the equation
`G.eta hd hG (Bulk.signed H T P) g = 0`, then `s := Bulk.solve G hd hG P g hg` is a solution
(`Bulk.Solution`).

* `Bulk.offShell G hd hG P g` is about arbitrary couplings: the regulated sums have limits without
  counterterms, and the left side of the master equation is the derivative of the effective action
  along eta (the Ward identity).
* `s.heat` is the existence of the effective action of a solution, and `s.master L hL` is the master
  equation on all test fields at the scale `L > 0`. Conversely, `Bulk.solution_iff` recovers a
  solution from the master equation at any one positive scale. For `Bulk.solution_iff_regulated` it
  is enough to know the limits of the regulated sums for one presentation of `g` by words.
* `s.operations` contains the differential, the bracket and the triple operation on interactions. By
  `s.unary` the first one is the differential of statement D5. `s.change f` is the solution after a
  change `f` of the parameters.
* Let `X` and `Y` be closed for the differential. By `s.corrected_pair_iff` one correction `Z` makes
  the perturbation `X ξ + Y ζ + Z ξ ζ` a solution for all infinitesimal parameters `ξ` and `ζ`, also
  after every change of the parameters, if and only if the bracket of `X` and `Y` is exact.

A density `F` defines a theory (`PairingData.Consistent`) if the couplings `F ⊗ r` are zeros of eta
for all parameter algebras and all even `r` in the nilpotent ideal. One value of `r` is not enough,
since it can be zero. `Bulk.fromDensity` is the solution for a given `r`, and `Bulk.family_iff`
expresses the condition on `F` with solutions. For finitely many fields and `T ≥ 2` it is enough to
consider one parameter algebra, `ℂ[r, ħ]/(r, ħ)³` (`Bulk.family_iff_truncated`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Bulk
open HTProof.Pairing Operator

variable {ι : Type} {H T : ℕ} (G : PairingData ι H T) (F : Alg G.odd H)

/-- **All couplings `F ⊗ r` are solutions**, for all parameter algebras and all even `r` in the
ideal. This includes the conditions that the propagator is graded symmetric and that `F` has the
parity of `H + T`. -/
def Family : Prop :=
  ∃ (hd : 0 < H + T) (hG : G.fields.Compatible) (hF : Homogeneous G.odd (H + T) F),
    ∀ {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {r : R} (hr : r ∈ P.ideal)
      (he : P.parity r = r), Solution G hd hG P (G.coupling P hF hr he)

variable {G F}

/-- **The solution for a density.** If `F` defines a theory, `F ⊗ r` is a solution for every even
parameter `r` in the ideal. -/
theorem fromDensity (h : G.Consistent F) {R : Type} [Ring R] [Algebra ℂ R]
    (P : Parameters R) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r) :
    Solution G h.pos h.compatible P (G.coupling P h.homogeneous hr he) :=
  solve G h.pos h.compatible P _ (h.eta_loop P hr he _)

/-- The change of the loop parameter is an involution. -/
theorem signed_signed {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) :
    signed H T (signed H T P) = P := by
  have hs : PairingData.loopSign (H + T) * PairingData.loopSign (H + T) = 1 := by
    unfold PairingData.loopSign
    split
    · rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    · exact one_mul _
  cases P
  simp only [signed, Parameters.withLoop, smul_smul, hs, one_smul]

/-- **A density defines a theory if and only if all couplings `F ⊗ r` are solutions.** The proof
uses the master equation only at the scale `L = 1`. -/
theorem family_iff : Family G F ↔ G.Consistent F := by
  constructor
  · rintro ⟨hd, hG, hF, test⟩
    refine ⟨hd, hG, hF, ?_⟩
    intro R _ _ P r hr he
    let S := signed H T P
    have hz := (G.wick_consistency S (G.coupling S hF hr he) hG hd 1 one_pos).mpr
      fun φ => (test S hr he).master 1 one_pos φ
    have h : ∀ (Q : Parameters R) (hq : Q = P) (hr' : r ∈ Q.ideal) (he' : Q.parity r = r),
        G.eta hd hG Q (G.coupling Q hF hr' he') = 0 →
        G.eta hd hG P (G.coupling P hF hr he) = 0 := by
      rintro Q rfl _ _ a
      exact a
    exact h _ (signed_signed (H := H) (T := T) P) hr he hz
  · intro h
    exact ⟨h.pos, h.compatible, h.homogeneous, fun P _ hr he => fromDensity h P hr he⟩

/-- **For `T ≥ 2` one parameter algebra and one scale are enough**, if there are finitely many
fields: all couplings `F ⊗ r` are solutions if and only if the master equation holds at one scale
`L > 0` for the coupling `F ⊗ r` over `ℂ[r, ħ]/(r, ħ)³`. In this algebra `r²` is not zero, and for
`T ≥ 2` graphs with loops do not contribute. -/
theorem family_iff_truncated [Fintype ι] (hT : 2 ≤ T) (hd : 0 < H + T)
    (hG : G.fields.Compatible) (hF : Homogeneous G.odd (H + T) F) (L : ℝ) (hL : 0 < L) :
    Family G F ↔ Master G hd hG (Parameters.truncated 3)
      (G.coupling _ hF (Parameters.coupling_mem 3) rfl) L := by
  rw [family_iff]
  constructor
  · exact fun h => (fromDensity h _ (Parameters.coupling_mem 3) rfl).master L hL
  · intro test
    let P := Parameters.truncated 3
    have hz := (G.wick_consistency P _ hG hd L hL).mpr fun φ => test φ
    apply G.consistent_of_classical hT hG hF
    exact G.class_zero_of_tmul (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
      ((G.eta_classical_two hT hd hG (signed H T P) hF (Parameters.coupling_mem 3) rfl).symm.trans
        (congrArg Subtype.val hz))

end HTProof.Bulk
