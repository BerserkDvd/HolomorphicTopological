module

public import HTProof.Bulk.Corrections
public import HTProof.Examples.Consistency

/-!
# Bulk HT theories

Import `HTProof.Bulk`. For a coupling `g` over `P`, use
`s := Bulk.solve G hd hG P g hg` with `hg : G.eta hd hG (Bulk.signed H T P) g = 0`.

* `Bulk.offShell G hd hG P g` gives the heat limits and Ward identity for arbitrary couplings.
* `s.heat` gives convergence without counterterms. `s.master L hL` tests every field at scale
  `L > 0`. Conversely, `Bulk.solution_iff` recovers a solution from any one positive scale.
  `Bulk.solution_iff_regulated` takes scalar limits for one presentation at that scale.
* `s.operations` provides the differential, binary bracket and triple homotopy.
  `s.unary` identifies the first with the D5 tangent map. `s.change f` gives the solution
  after a change of parameter algebra.
* For closed directions, `s.corrected_pair_iff` tests whether one mixed correction
  works after every change of parameters. The obstruction is the class of their bracket.
* `Bulk.fromDensity` specializes a consistent density to any even coefficient in the ideal.

Consistency of F quantifies over *every* parameter algebra and every even
coefficient in the nilpotent ideal. A single coefficient could be zero.
With finitely many letters and T ≥ 2 the order-three truncation already detects consistency.
-/

@[expose] public section
noncomputable section
namespace HTProof.Bulk
open HTProof.Pairing Operator

variable {ι : Type} {H T : ℕ} (G : PairingData ι H T) (F : Alg G.odd H)

/-- All conclusions of the heat and tangent theorems for the whole family F ⊗ r. -/
def Family : Prop :=
  ∃ (hd : 0 < H + T) (hG : G.fields.Compatible) (hF : Homogeneous G.odd (H + T) F),
    ∀ {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {r : R} (hr : r ∈ P.ideal)
      (he : P.parity r = r), Solution G hd hG P (G.coupling P hF hr he)

variable {G F}

/-- The same signed zero supplies heat convergence and the tangent complex. -/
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

/-- The converse uses the graph equation at just L = 1. The rescaling of
the loop parameter is involutive, including at T = 0. -/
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

/-- For T ≥ 2, testing every field at one scale over ℂ[r,ℏ]/(r,ℏ)³ is
equivalent to the full family. Here r² survives and the weights of all loops vanish. -/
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
