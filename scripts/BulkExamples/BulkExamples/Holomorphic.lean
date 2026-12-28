module

public import BulkExamples.Model
public import HTProof.Examples.AbelianExact

/-!
# Purely holomorphic abelian gauge theory

Cancellation of the signed power sum is necessary and sufficient for the
entire family. A nonzero charge certifies that the density survives in the
interaction quotient, even when its anomaly vanishes.
-/

@[expose] public section
noncomputable section
namespace BulkExamples
open HTProof.Pairing Operator Examples
open scoped Classical

variable {β : Type} [Fintype β] {H : ℕ}

theorem holomorphic_iff (hH : 0 < H) (s : β → Bool) (q : β → ℂ) :
    Family (Abelian.free H s) (Abelian.density H s q) ↔
      ∑ i, (-1) ^ (s i).toNat * q i ^ (H + 1) = 0 :=
  family_iff.trans (abelian_iff hH s q)

/-- The Wick master equation at one scale detects the anomaly as soon as
the monomial ℏ r^(H+1) survives. This condition excludes false positives
from truncating before the first loop. -/
theorem holomorphic_test (hH : 0 < H) (s : β → Bool) (q : β → ℂ)
    {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {r : R}
    (hr : r ∈ P.ideal) (he : P.parity r = r) (visible : P.hbar * r ^ (H+1) ≠ 0)
    (L : ℝ) (hL : 0 < L) :
    let G := Abelian.free H s
    Master G hH (cotangent_compatible H 0 _) P
      (G.coupling P (Abelian.density_parity s hH q) hr he) L ↔
      ∑ i, (-1) ^ (s i).toNat * q i ^ (H + 1) = 0 := by
  let G := Abelian.free H s
  let S := signed H 0 P
  constructor
  · intro h
    have hz := (G.wick_consistency P _ (cotangent_compatible H 0 _) hH L hL).mpr fun φ => h φ
    have hs : PairingData.loopSign (H+0) ≠ 0 := by
      unfold PairingData.loopSign
      split <;> simp
    have hv : S.hbar * r ^ (H+1) ≠ 0 := by
      change (PairingData.loopSign (H+0) • P.hbar) * _ ≠ 0
      rw [smul_mul_assoc]
      exact smul_ne_zero hs visible
    have h1 := (abelian_eta_eq hH s q S hr he).symm.trans (congrArg Subtype.val hz)
    have h2 := (smul_eq_zero.mp (HolomorphicGauge.zero_of_tmul hv h1)).resolve_right
      (Abelian.anomalyClass_ne_zero s)
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero
      (neg_ne_zero.mpr (HolomorphicGauge.anomalySign_ne_zero H))
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
  · intro h
    exact (fromDensity ((abelian_iff hH s q).mpr h) P hr he).master L hL

/-- A single finite test for the full holomorphic family, including H = 2
where the Wick loop parameter has the opposite sign. -/
theorem holomorphic_truncated (hH : 0 < H) (s : β → Bool) (q : β → ℂ)
    (L : ℝ) (hL : 0 < L) :
    let G := Abelian.free H s
    Family G (Abelian.density H s q) ↔
      Master G hH (cotangent_compatible H 0 _) (Parameters.truncated (H + 3))
        (G.coupling _ (Abelian.density_parity s hH q) (Parameters.coupling_mem (H + 3)) rfl) L :=
  (holomorphic_iff hH s q).trans
    (holomorphic_test hH s q _ (Parameters.coupling_mem (H + 3)) rfl
      (HolomorphicGauge.parameter_ne_zero H) L hL).symm

/-- A negative control. One charged matter field cannot give such a family. -/
theorem anomalous (hH : 0 < H) (b : Bool) {q : ℂ} (hq : q ≠ 0) :
    ¬ Family (Abelian.free H fun _ : Unit => b)
        (Abelian.density H (fun _ => b) fun _ => q) :=
  fun h => abelian_single hH b hq (family_iff.mp h)

theorem charged_ne (H : ℕ) (s : β → Bool) (q : β → ℂ) (i : β) (hi : q i ≠ 0) :
    (Abelian.free H s).localClass (Abelian.density H s q) ≠ 0 := by
  apply detect (Abelian.free H s) (.inr (.inr i)) (.inl (.inl ())) (.inl (.inr i))
  unfold Abelian.density Abelian.momentum Abelian.gauge Abelian.matter
  rw [euler_partial _ _ _ (by
    intro p hp
    simp [partialJet_mul, partialJet_jet, Ne.symm hp])]
  simp [partialJet_mul, partialJet_jet, ite_mul, hi]

/-- One even and one odd matter field of charge one. The anomaly cancels
in every holomorphic dimension, including the quadratic and quartic tests. -/
def paired (H : ℕ) (hH : 0 < H) : Model H 0 where
  letters := (Unit ⊕ Bool) ⊕ (Unit ⊕ Bool)
  G := Abelian.free H id
  F := Abelian.density H id fun _ => 1
  nonzero := charged_ne H id _ false one_ne_zero
  consistent := (abelian_iff hH id _).mpr (by simp)

/-- The charges 1, 5, -7, -8, 9 cancel a cubic anomaly without pairing
opposite charges. This is the case d = 2 where the Wick loop sign is -1. -/
def chiral : Model 2 0 where
  letters := (Unit ⊕ Fin 5) ⊕ (Unit ⊕ Fin 5)
  G := Abelian.free 2 fun _ => false
  F := Abelian.density 2 (fun _ => false) ![1,5,-7,-8,9]
  nonzero := charged_ne 2 (fun _ : Fin 5 => false) ![1,5,-7,-8,9] 0 one_ne_zero
  consistent := abelian_chiral

/-- Two even and two odd matter fields with no equal opposite-parity
charges. The two fourth-power sums are both 635318657. -/
def quarticParity : Fin 4 → Bool := ![false, false, true, true]

def quarticCharges : Fin 4 → ℂ := ![59, 158, 133, 134]

def quartic : Model 3 0 where
  letters := (Unit ⊕ Fin 4) ⊕ (Unit ⊕ Fin 4)
  G := Abelian.free 3 quarticParity
  F := Abelian.density 3 quarticParity quarticCharges
  nonzero := charged_ne 3 quarticParity quarticCharges 0 (by norm_num [quarticCharges])
  consistent := (abelian_iff (by decide) quarticParity quarticCharges).mpr (by
    norm_num [Fin.sum_univ_four, quarticParity, quarticCharges])

/-- The same spectrum fails the quadratic anomaly test. At every positive
scale, some test field detects the anomaly over ℂ[r,ℏ]/(r,ℏ)⁴. -/
theorem quartic_fails_in_one (L : ℝ) (hL : 0 < L) :
    let G := Abelian.free 1 quarticParity
    ¬ Master G one_pos (cotangent_compatible 1 0 _) (Parameters.truncated 4)
      (G.coupling _ (Abelian.density_parity quarticParity one_pos quarticCharges)
        (Parameters.coupling_mem 4) rfl) L := by
  intro G h
  have bad := (holomorphic_test (H := 1) one_pos quarticParity quarticCharges _
    (Parameters.coupling_mem 4) rfl (HolomorphicGauge.parameter_ne_zero 1) L hL).mp h
  norm_num [Fin.sum_univ_four, quarticParity, quarticCharges] at bad

end BulkExamples
