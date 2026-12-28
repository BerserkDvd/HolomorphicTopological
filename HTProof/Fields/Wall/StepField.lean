module

public import HTProof.Fields.IntrinsicFields
public import HTProof.Fields.WordFamily
public import HTProof.Universal.Wall.Leaf

/-!
# One more pair of fields, which makes a step function

Layer F, for statement D13 of `SPEC.md`. The bulk is `ℂ^h × ℝ^(t+1)`, and the wall is where the last
real coordinate is zero. To the free theory of the bulk one adds an even field `e` and its partner
`f` (`withStep`). The constant source `(-1)^(h+t) j f` on the wall (`source`) makes `e` jump by `j`.
If the test function of `e` is `m + ½ j erf(u/√L)`, where `u` is the height, a letter `e` at a bulk
vertex becomes the step function `m + ½ j sign u`, and on the wall it becomes `m`.

A `StepWord` is a word of the given theory with letters `e`, with derivatives, in front.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul
open scoped Classical

namespace Operator.PairingData

variable {ι : Type} {H T : ℕ}

/-- **The free theory with one more pair of fields**: the even field `e`, with the label
`.inr false`, and its partner `f`, with the label `.inr true`. -/
def withStep (G : PairingData ι H T) : PairingData (ι ⊕ Bool) H T where
  odd := Sum.elim G.odd fun x => x && (H+T-1).bodd
  pair
    | .inl i, .inl j => G.pair i j
    | .inr false, .inr true => (-1 : ℂ)^(H+T)
    | .inr true, .inr false => 1
    | _, _ => 0
  parity := by
    have h1 : (-1 : ℂ)^((H+T-1).bodd).toNat = (-1 : ℂ)^(H+T-1) := by
      rw [← Nat.mod_two_of_bodd, ← neg_one_pow_eq_pow_mod_two]
    rintro (i | _ | _) (j | _ | _) hne
    all_goals first | exact (hne rfl).elim | exact G.parity i j hne | simpa using h1

theorem withStep_compatible {G : PairingData ι H T} (hG : G.fields.Compatible) :
    G.withStep.fields.Compatible := by
  have h1 : (-1 : ℂ)^(H+T) * (-1 : ℂ)^(H+T) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rintro (i | _ | _) (j | _ | _)
  all_goals first
    | exact hG i j
    | exact (mul_zero _).symm
    | (simp [fields, withStep, Operator.exchange, h1])

end Operator.PairingData

/-- A word of the theory with letters `e` in front of it. The letter `i` of these is
`jet i (∂) e`. -/
structure StepWord (ν : Type) (H : ℕ) where
  len : ℕ
  jet : Fin len → MvPolynomial (Fin H) ℂ
  word : JetWord ν H

namespace StepWord

variable {ν μ : Type} {H : ℕ} (x : StepWord ν H)

/-- The word in the theory with more fields. Here `i` is the inclusion of the labels, and `e` is the
label of the new letters. -/
def toWord (i : ν → μ) (e : μ) : JetWord μ H where
  len := x.len + x.word.len
  pos := Nat.add_pos_right _ x.word.pos
  label := Fin.append (fun _ => e) (i ∘ x.word.label)
  jet := Fin.append x.jet x.word.jet

/-- The value of the letters `e` for a constant function `e = c`. -/
def value (c : ℂ) : ℂ := ∏ i, MvPolynomial.constantCoeff (x.jet i) * c

/-- The step function of the letters `e`: the value for `e = m - j/2` below the wall and for
`e = m + j/2` above it. Here `m` is the mean value of `e`, and `j` is its jump. -/
def step (m j : ℂ) : Bool → ℂ := fun s => x.value (if s then m + j/2 else m - j/2)

end StepWord

/-- A finite family of such words with coefficients. -/
structure StepFamily (ν : Type) (H : ℕ) (R : Type) where
  Index : Type
  finite : Fintype Index
  word : Index → StepWord ν H
  parity : Index → ℕ
  coeff : Index → R

attribute [instance] StepFamily.finite

namespace StepFamily

variable {ν μ R : Type} {H : ℕ} (b : StepFamily ν H R)

/-- The words in the theory with more fields. -/
def lift (i : ν → μ) (e : μ) : Family μ H R :=
  ⟨b.Index, b.finite, fun k => (b.word k).toWord i e, b.parity, b.coeff⟩

/-- The words without the letters `e`. -/
def core : Family ν H R := ⟨b.Index, b.finite, fun k => (b.word k).word, b.parity, b.coeff⟩

/-- The words with the value of the letters `e` for `e = c` in the coefficients. -/
def coreAt [Ring R] [Algebra ℂ R] (c : ℂ) : Family ν H R :=
  ⟨b.Index, b.finite, fun k => (b.word k).word, b.parity, fun k => (b.word k).value c • b.coeff k⟩

/-- The step functions of the words, for the mean value `m` and the jump `j` of `e`. -/
def step (m j : ℂ) : b.core.Index → Bool → ℂ := fun k => (b.word k).step m j

end StepFamily

namespace Defect.Intrinsic

variable {ι κ σ J R : Type} [LinearOrder σ] {h t : ℕ}

/-- The inclusion of the letters on the wall. -/
def stepWallLabel : Label ι κ 0 → Label (ι ⊕ Bool) κ 0 := Sum.map (fun b => (.inl b.1, b.2)) id

/-- The words of the bulk in the theory with more fields. -/
abbrev bulkLift (b : StepFamily ι (h+0) R) : Family (ι ⊕ Bool) (h+0) R := b.lift .inl (.inr false)

/-- The words on the wall in the theory with more fields. -/
abbrev wallLift (y : StepFamily (Label ι κ 0) h R) : Family (Label (ι ⊕ Bool) κ 0) h R :=
  y.lift stepWallLabel (.inl (.inr false, 0))

variable (ι κ h t R) in
/-- **The source of the jump**: the word `f` on the wall with the coefficient `(-1)^(h+t) j`. It
makes `e` jump by `j`. -/
def source [Ring R] [Algebra ℂ R] (j : ℂ) : Family (Label (ι ⊕ Bool) κ 0) h R where
  Index := Unit
  finite := inferInstance
  word := fun _ => ⟨1, one_pos, fun _ => .inl (.inr true, 0), fun _ => 1⟩
  parity := fun _ => 0
  coeff := fun _ => (leafSign h t * j) • 1

section Test

variable {H T : ℕ}

/-- **The test field of the theory with more fields**, with the component `E` for `e` and zero for
`f`. -/
def liftedTest {G : PairingData ι H T} (φ : TestField G.odd H T σ J) (E : Space H T → ℂ)
    (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hE' : HasCompactSupport E) :
    TestField G.withStep.odd H T σ (Option J) where
  fn
    | .inl i, some j => φ.fn i j
    | .inr false, none => E
    | _, _ => 0
  smooth := by
    rintro (i | _ | _) (_ | j)
    exacts [contDiff_const, φ.smooth i j, hE, contDiff_const, contDiff_const, contDiff_const]
  compact := by
    rintro (i | _ | _) (_ | j)
    exacts [.zero, φ.compact i j, hE', .zero, .zero, .zero]
  forms
    | .inl i, some j => φ.forms i j
    | _, _ => ∅
  params
    | .inl i, some j => φ.params i j
    | _, _ => ∅
  parity := by
    rintro (i | _ | _) (_ | j) hne
    · exact (hne rfl).elim
    · exact φ.parity i j hne
    · simp [PairingData.withStep]
    all_goals exact (hne rfl).elim

/-- A test field with one more component, which is zero. -/
def padTest {odd : κ → Bool} (ψ : TestField odd H T σ J) : TestField odd H T σ (Option J) where
  fn i j := j.elim 0 (ψ.fn i)
  smooth := by rintro i (_ | j); exacts [contDiff_const, ψ.smooth i j]
  compact := by rintro i (_ | j); exacts [HasCompactSupport.zero, ψ.compact i j]
  forms i j := j.elim ∅ (ψ.forms i)
  params i j := j.elim ∅ (ψ.params i)
  parity := by rintro i (_ | j) hne; exacts [(hne rfl).elim, ψ.parity i j hne]

end Test

end Defect.Intrinsic
end HTProof.Pairing
end
