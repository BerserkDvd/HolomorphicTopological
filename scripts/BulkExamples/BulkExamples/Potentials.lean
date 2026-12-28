module

public import BulkExamples.Model
public import HTProof.Examples.ChargedPotential
public import HTProof.Examples.OneConstraint
public import HTProof.Examples.Superpotential

/-! Concrete interactions with a topological direction. -/

@[expose] public section
noncomputable section
namespace BulkExamples
open HTProof.Pairing Operator Examples MvPolynomial
open scoped Classical

/-- One topological direction suffices for densities linear in the momenta.
The coefficient of r² detects the class of 𝒬 applied to the density. -/
theorem momentum_truncated {H T : ℕ} {κ : Type} [Fintype κ] {o : κ → Bool}
    (D : MomentumData H T o) (hT : 1 ≤ T) (L : ℝ) (hL : 0 < L) :
    let G := cotangent H T o
    let hd := Nat.add_pos_right H hT
    Family G D.density ↔ Master G hd (cotangent_compatible H T o) (Parameters.truncated 3)
      (D.interaction hd _ (Parameters.coupling_mem 3) rfl) L := by
  intro G hd
  rw [family_iff]
  constructor
  · exact fun h => (fromDensity h _ (Parameters.coupling_mem 3) rfl).master L hL
  · intro test
    let P := Parameters.truncated 3
    have hz := (G.wick_consistency P _ (cotangent_compatible H T o) hd L hL).mpr fun φ => test φ
    apply (D.consistent_iff hT).mpr
    exact G.class_zero_of_tmul (pow_ne_zero _ (by norm_num))
      ((D.eta_momentum hT (signed H T P) (Parameters.coupling_mem 3) rfl).symm.trans
        (congrArg Subtype.val hz))

/-- For arbitrary charges on X, Y, Z, the single-scale condition for
gauged XYZ is exactly the vanishing of the total charge. -/
theorem xyz_test (q : Fin 3 → ℂ) (L : ℝ) (hL : 0 < L) :
    let D := Charged.data (H := 1) (T := 1) (by decide) q (X 0 * X 1 * X 2)
    Master (cotangent 1 1 (Charged.odd (Fin 3))) (by decide) (cotangent_compatible 1 1 _)
      (Parameters.truncated 3) (D.interaction (by decide) _ (Parameters.coupling_mem 3) rfl) L ↔
      q 0 + q 1 + q 2 = 0 := by
  intro D
  refine (momentum_truncated D le_rfl L hL).symm.trans ?_
  unfold D
  rw [family_iff, Charged.density_eq, charged_iff le_rfl (by decide), Fin.sum_univ_three]
  constructor
  · intro h
    simpa using congrArg (MvPolynomial.eval (fun _ => (1 : ℂ))) h
  · intro h
    have e : C (q 0) + C (q 1) + C (q 2) = (0 : MvPolynomial (Fin 3) ℂ) := by
      rw [← map_add, ← map_add, h, map_zero]
    simp
    linear_combination X 0 * X 1 * X 2 * e

/-- Quantum mechanics with one constraint h(q,p) = qp. -/
def mechanics : Model 0 1 where
  letters := (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)
  G := cotangent 0 1 (OneConstraint.constraintOdd Unit)
  F := jet _ (.inl (.inl ())) 0 * OneConstraint.phasePolynomial
    (X (.inl ()) * X (.inr ()))
  consistent := oneConstraint _
  nonzero := by
    rw [map_mul (OneConstraint.phasePolynomial (β := Unit)), OneConstraint.phasePolynomial,
      centralEval_X, centralEval_X, ← mul_assoc]
    exact cubic_ne (cotangent 0 1 (OneConstraint.constraintOdd Unit))
      (.inl (.inl ())) (.inl (.inr ())) (.inr (.inr ()))
      (by decide) (by decide) (by decide)

/-- The topological Landau-Ginzburg model with superpotential XYZ. -/
def landau : Model 0 2 where
  letters := Fin 3 ⊕ Fin 3
  G := cotangent 0 2 fun _ => false
  F := evenPolynomial 0 2 (X 0 * X 1 * X 2)
  consistent := landauGinzburg (by decide) (by decide) _
  nonzero := by
    simp only [evenPolynomial, map_mul, centralEval_X]
    exact cubic_ne (cotangent 0 2 fun _ : Fin 3 => false) (.inl 0) (.inl 1) (.inl 2)
      (by decide) (by decide) (by decide)

/-- The neutral XYZ interaction with gauge charges 1, -1, 0. Differentiate
in the first momentum to isolate the charged term from the potential. -/
def gaugedXYZ : Model 1 1 where
  letters := (Unit ⊕ Fin 3) ⊕ (Unit ⊕ Fin 3)
  G := cotangent 1 1 (Charged.odd (Fin 3))
  F := chargedDensity 1 1 ![1,-1,0] (X 0 * X 1 * X 2)
  consistent := charged_xyz (by decide) (by decide)
  nonzero := by
    apply detect _ (.inr (.inr 0)) (.inl (.inl ())) (.inl (.inr 0))
    rw [chargedDensity, Fin.sum_univ_three, map_mul, map_mul, Charged.polynomial_X,
      Charged.polynomial_X, Charged.polynomial_X]
    unfold Charged.momentum Charged.gauge Charged.matter
    rw [euler_partial _ _ _ (by
      intro p hp
      simp [partialJet_mul, partialJet_jet, Ne.symm hp])]
    simp [partialJet_mul, partialJet_jet]

/-- BF theory for the Heisenberg algebra. This example works for any positive
total dimension, independently of the low-dimensional list. -/
def bf (H T : ℕ) (hd : 0 < H + T) : Model H T where
  letters := Fin 3 ⊕ Fin 3
  G := cotangent H T fun _ => true
  F := jet _ (.inr 2) 0 * jet _ (.inl 0) 0 * jet _ (.inl 1) 0
  consistent := heisenberg hd
  nonzero := cubic_ne (cotangent H T fun _ : Fin 3 => true)
    (.inr 2) (.inl 0) (.inl 1) (by decide) (by decide) (by decide)

end BulkExamples
