module

public import HTProof.Universal.Wall.Leaf
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The functions of the additional letters

Layer U, for statement D13 of `SPEC.md`. For the proof of D13 the bulk theory gets an additional
even field `e` and its conjugate `f`. The field `f` occurs only in a source on the wall, which is
proportional to a number `j`. A letter `P(∂) e` of a vertex, with a polynomial `P` in the
holomorphic derivatives, is either evaluated on the test function `E` of `e`, or it is joined to a
source. The source, integrated over the wall and over the time of its edge up to `L`, gives the
function `½ sign u - ½ erf(u/√L)` of the height `u` of the vertex. So together the letter gives the
function `P(∂) E + P(0) j (½ sign u - ½ erf(u/√L))` of the position of the vertex (`letterWeight`).

The test functions `plateau L j m k` are smooth with compact support, and for `k → ∞` they tend to
`m + ½ j erf(u/√L)`. Then the function of the letter tends to `P(0) (m + ½ j sign u)`
(`limitWeight`), which is a step function of the height. This file contains only the definitions.
The statements about the limits are proved in `HeightFunctions.lean` (`plateau_limit`) and in
`LetterFunctions.lean` (`letterWeight_plateauLimit`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open scoped Classical

variable {H T : ℕ}

/-- The holomorphic derivative of a function of one position. -/
def spaceDeriv (a : Fin H) (f : Space H T → ℂ) (x : Space H T) : ℂ :=
  (fderiv ℝ f x (Pi.single a 1, 0) + Complex.I * fderiv ℝ f x (Pi.single a (-Complex.I), 0)) / 2

/-- The polynomial `P` in the holomorphic derivatives, applied to a function of one position. -/
def applyJet (P : MvPolynomial (Fin H) ℂ) (E : Space H T → ℂ) (x : Space H T) : ℂ :=
  ∑ p ∈ P.support, P.coeff p * (Finsupp.toMultiset p).toList.foldl (fun f a => spaceDeriv a f) E x

/-- The coefficients of the differential of a function of one position, along the antiholomorphic
and the real directions. -/
def spaceSlope (E : Space H T → ℂ) (x : Space H T) (i : Fin H ⊕ₗ Fin T) : ℂ :=
  fderiv ℝ E x ((frame H T).re (Sum.inlₗ i)).1 +
    Complex.I * fderiv ℝ E x ((frame H T).im (Sum.inlₗ i)).1

variable {h t : ℕ} (L : ℝ) (j : ℂ) (E : Space (h+0) (t+1) → ℂ)

/-- **The function which a letter `P(∂) e` gives.** -/
def letterWeight (P : MvPolynomial (Fin (h+0)) ℂ) (x : Space (h+0) (t+1)) : ℂ :=
  applyJet P E x + MvPolynomial.constantCoeff P * j * (jump L (height x) : ℂ)

/-- Its differential, without the jump at the wall. -/
def letterSlope (P : MvPolynomial (Fin (h+0)) ℂ) (x : Space (h+0) (t+1))
    (i : Fin (h+0) ⊕ₗ Fin (t+1)) : ℂ :=
  spaceSlope (applyJet P E) x i + if i = toLex (.inr (Fin.last t)) then
    MvPolynomial.constantCoeff P * j * (jumpSlope L (height x) : ℂ) else 0

/-- The product of these functions for a list of letters. -/
def lettersWeight (S : List (MvPolynomial (Fin (h+0)) ℂ)) (x : Space (h+0) (t+1)) : ℂ :=
  (S.map fun P => letterWeight L j E P x).prod

/-- The differential of the product, without the jumps. -/
def lettersSlope : List (MvPolynomial (Fin (h+0)) ℂ) → Space (h+0) (t+1) →
    (Fin (h+0) ⊕ₗ Fin (t+1)) → ℂ
  | [], _, _ => 0
  | P :: S, x, i => letterSlope L j E P x i * lettersWeight L j E S x +
      letterWeight L j E P x * lettersSlope S x i

/-- The test form times the functions of the letters `S v` at each vertex `v`. -/
def lettersMap (S : ℕ → List (MvPolynomial (Fin (h+0)) ℂ)) : FormMap (h+0) (t+1) :=
  weightMap fun v => lettersWeight L j E (S v)

/-- The differential of this form, without the jumps at the wall. -/
def lettersDifferential (S : ℕ → List (MvPolynomial (Fin (h+0)) ℂ)) : FormMap (h+0) (t+1) :=
  weightDifferential (fun v => lettersWeight L j E (S v)) fun v => lettersSlope L j E (S v)

/-- The function `m + ½ j sign u` of the height, which is `m` on the wall. -/
def stepValue (m : ℂ) (x : Space (h+0) (t+1)) : ℂ := m + j * ((SignType.sign (height x) : ℝ) : ℂ)/2

/-- The test form times the values of the letters for `e = m + ½ j sign u`. -/
def limitWeight (m : ℂ) (S : ℕ → List (MvPolynomial (Fin (h+0)) ℂ)) :
    ℕ → Space (h+0) (t+1) → ℂ :=
  fun v x => ((S v).map fun P => MvPolynomial.constantCoeff P * stepValue j m x).prod

/-- A smooth function with compact support which is one near zero. -/
def cutoff (x : Space H T) : ℂ :=
  ((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : Space H T)) x : ℝ)

/-- **The test functions for `e`**: they are smooth with compact support, and for `k → ∞` they tend
to `m + ½ j erf(u/√L)`, where `u` is the height. -/
def plateau (m : ℂ) (k : ℕ) (x : Space (h+0) (t+1)) : ℂ :=
  cutoff (((k : ℝ)+1)⁻¹ • x) * (m + j * (halfErf L (height x) : ℂ))

end HTProof
end
