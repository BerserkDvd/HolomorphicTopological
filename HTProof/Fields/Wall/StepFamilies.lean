module

public import HTProof.Fields.FiniteCoupling
public import HTProof.Fields.Wall.StepEvaluation

/-!
# Families of words with letters `e`

Layer F, for statement D13 of `SPEC.md`. In the theory with the additional letters `e` and `f`
consider a family of words of the given theory with letters `e` in front of them (`StepFamily`).

* Its words have the same parities as the words without the letters `e`
  (`StepLabels.homogeneous_lift`), and they contain a letter of the fields on the wall if these do
  so (`smallOnDefect_lift`).
* For `e = z` its value is the value of the family `StepFamily.coreAt z` of words of the given
  theory (`StepLabels.evaluate_lift`).
* A family of words of the given theory is a family without letters `e` (`StepFamily.plain`). Its
  value depends only on the value in the given theory (`StepLabels.plain_value`).

The source of the letter `f` is a coupling on the wall which need not be small
(`source_homogeneous`, `SmallOnDefect.add_source`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Koszul Operator TensorProduct JetWord
open scoped Classical

namespace StepFamily

variable {μ ν R V : Type} {H T : ℕ}

/-- Two families together. -/
def add (b b' : StepFamily ν H R) : StepFamily ν H R :=
  ⟨b.Index ⊕ b'.Index, inferInstance, Sum.elim b.word b'.word, Sum.elim b.parity b'.parity,
    Sum.elim b.coeff b'.coeff⟩

/-- The same words with the images of the coefficients under a map. -/
def map (b : StepFamily ν H R) (u : R → V) : StepFamily ν H V :=
  ⟨b.Index, b.finite, b.word, b.parity, u ∘ b.coeff⟩

/-- The words of a family without letters `e`. -/
def plain (b : Family ν H R) : StepFamily ν H R :=
  ⟨b.Index, b.finite, fun k => ⟨0, Fin.elim0, b.word k⟩, b.parity, b.coeff⟩

variable [Ring R] [Algebra ℂ R]

/-- The words of two families together have the total parity `d`, if this holds for both. -/
theorem homogeneous_add {F : PairingData μ H T} {P : Parameters R} {d : ℕ} {b b' : StepFamily ν H R}
    {i : ν → μ} {e : μ} (h1 : (b.lift i e).Homogeneous F P d)
    (h2 : (b'.lift i e).Homogeneous F P d) : ((b.add b').lift i e).Homogeneous F P d :=
  Sum.forall.mpr ⟨h1, h2⟩

theorem value_lift_add (F : PairingData μ H T) (b b' : StepFamily ν H R) (i : ν → μ) (e : μ) :
    ((b.add b').lift i e).value F = (b.lift i e).value F + (b'.lift i e).value F :=
  Fintype.sum_sum_type _

omit [Ring R] [Algebra ℂ R] in
theorem value_plain (b : Family ν H R) (z : ℂ) (k : b.Index) : ((plain b).word k).value z = 1 :=
  Fin.prod_univ_zero _

/-- Words without letters `e` do not depend on the value of `e`. -/
theorem plain_coreAt (b : Family ν H R) (z : ℂ) : (plain b).coreAt z = b := by
  have h1 : (fun k => ((plain b).word k).value z • (plain b).coeff k) = b.coeff := funext fun k =>
    (congrArg (· • b.coeff k) (value_plain b z k)).trans (one_smul _ _)
  exact congrArg (Family.mk b.Index b.finite b.word b.parity) h1

end StepFamily

namespace StepLabels

variable {μ ν R : Type} {H T d : ℕ} [Ring R] [Algebra ℂ R] {F : PairingData μ H T}
  {G : PairingData ν H T} {c : μ → ν ⊕ Bool} {i : ν → μ} {e : μ} (hc : StepLabels F G c i e)
  {P : Parameters R}

include hc

theorem degree_toWord (w : StepWord ν H) : degree F.odd (w.toWord i e) = degree G.odd w.word := by
  unfold JetWord.degree oddPlaces
  rw [Finset.card_filter, Finset.card_filter]
  change ∑ j : Fin (w.len + w.word.len), (if F.odd (Fin.append (fun _ => e) (i ∘ w.word.label) j) =
    true then 1 else 0) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hc.even, Function.comp_apply, hc.odd_old]
  simp

/-- The letters `e` do not change the parities. -/
theorem homogeneous_lift {b : StepFamily ν H R} :
    (b.lift i e).Homogeneous F P d ↔ b.core.Homogeneous G P d :=
  forall_congr' fun k => and_congr_left' (Eq.congr_left
    (congrArg (fun n => (-1 : ℂ)^(n + b.parity k)) (hc.degree_toWord (b.word k))))

theorem homogeneous_coreAt {b : StepFamily ν H R} (hb : (b.lift i e).Homogeneous F P d) (z : ℂ) :
    (b.coreAt z).Homogeneous G P d := fun k => ⟨(hc.homogeneous_lift.mp hb k).1, by
  change P.parity ((b.word k).value z • b.coeff k) = (-1 : ℂ)^b.parity k • _ • b.coeff k
  rw [map_smul, smul_comm]
  exact congrArg _ (hb k).2⟩

omit hc in
theorem small_coreAt {b : StepFamily ν H R} (hb : (b.lift i e).Small P) (z : ℂ) :
    (b.coreAt z).Small P := fun k => (P.ideal.restrictScalars ℂ).smul_mem _ (hb k)

/-! ### Values for `e = z` -/

theorem evaluate_value (z : ℂ) (f : Family μ H R) : (hc.evaluate z).rTensor R (f.value F) =
    ∑ k, hc.evaluate z (F.wordClass (f.word k)) ⊗ₜ[ℂ] f.coeff k :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => LinearMap.rTensor_tmul _ _ _ _)

/-- **The value of a family of words with letters `e`** for `e = z`. -/
theorem evaluate_lift (b : StepFamily ν H R) (z : ℂ) :
    (hc.evaluate z).rTensor R ((b.lift i e).value F) = (b.coreAt z).value G := by
  rw [hc.evaluate_value]
  exact Finset.sum_congr rfl fun k _ => (congrArg (· ⊗ₜ[ℂ] b.coeff k)
    (hc.evaluate_toWord z (b.word k))).trans (smul_tmul _ _ _)

/-- Words with only letters `e` do not contribute to the value for `e = z`. -/
theorem evaluate_presented (z : ℂ) (b : StepFamily ν H R) {u : Family μ H R}
    (hu : ∀ k l, (u.word k).label l = e) :
    (hc.evaluate z).rTensor R ((b.lift i e).value F + u.value F) = (b.coreAt z).value G := by
  have h1 : (hc.evaluate z).rTensor R (u.value F) = 0 := by
    rw [hc.evaluate_value]
    refine Finset.sum_eq_zero fun _ _ => ?_
    rw [hc.evaluate_pure z fun _ => by rw [hu, hc.new], zero_tmul]
  rw [map_add, h1, add_zero, hc.evaluate_lift]

/-- The words of a family of the given theory keep their total parity. -/
theorem _root_.HTProof.Pairing.StepFamily.plain_homogeneous {b : Family ν H R}
    (hb : b.Homogeneous G P d) : ((StepFamily.plain b).lift i e).Homogeneous F P d :=
  hc.homogeneous_lift.mpr hb

/-- **The inclusion of the interactions of the given theory.** -/
def inclusion : In G.odd H →ₗ[ℂ] In F.odd H :=
  descendAlg (mapLetters hc.odd_old) (mapLetters_derivative hc.odd_old)

/-- The value of a family of words of the given theory in the theory with the additional letters
depends only on its value. -/
theorem plain_value (b : Family ν H R) :
    ((StepFamily.plain b).lift i e).value F = hc.inclusion.rTensor R (b.value G) := by
  refine Eq.symm ((map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_))
  refine (LinearMap.rTensor_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[ℂ] b.coeff k) ?_)
  have h1 : (F.fields.letters fun _ : Fin 0 => e).realize (tensorJets (H := H) Fin.elim0) = 1 := by
    have h2 : tensorJets (H := H) (Fin.elim0 : Fin 0 → _) = monomial 0 1 := by simp [tensorJets]
    rw [h2, Letters.realize_monomial, one_smul]
    rfl
  change hc.inclusion (G.wordClass (b.word k)) =
    F.wordClass ((⟨0, Fin.elim0, b.word k⟩ : StepWord ν H).toWord i e)
  rw [G.wordClass_eq, inclusion, descendAlg_class, F.wordClass_eq, hc.operator_toWord]
  exact congrArg _ ((congrArg (· * _) h1).trans (one_mul _)).symm

end StepLabels

/-! ### The words on the wall and the source -/

namespace Defect.Intrinsic

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t : ℕ}
  {P : Parameters R}

omit [Ring R] [Algebra ℂ R] in
/-- The letters of a word on the wall after the letters `e`. -/
theorem wallLift_label (y : StepFamily (Label ι κ 0) h R) (k : y.Index)
    (j : Fin (y.word k).word.len) : ((wallLift y).word k).label (Fin.natAdd (y.word k).len j) =
      stepWallLabel ((y.word k).word.label j) :=
  Fin.append_right (fun _ => (.inl (.inr false, 0) : Label (ι ⊕ Bool) κ 0))
    (stepWallLabel ∘ (y.word k).word.label) j

omit [Ring R] [Algebra ℂ R] in
/-- A word on the wall with letters `e` has only letters of the bulk, if and only if this holds for
the word without the letters `e`. -/
theorem wallLift_isLeft (y : StepFamily (Label ι κ 0) h R) (k : y.Index) :
    (∀ j, (((wallLift y).word k).label j).isLeft) ↔ ∀ j, ((y.word k).word.label j).isLeft := by
  have h1 (j : Fin (y.word k).word.len) : (((wallLift y).word k).label
      (Fin.natAdd (y.word k).len j)).isLeft = ((y.word k).word.label j).isLeft :=
    (congrArg Sum.isLeft (wallLift_label y k j)).trans (Sum.isLeft_map _ _ _)
  refine ⟨fun hj j => (h1 j).symm.trans (hj _), fun hj j => ?_⟩
  refine Fin.addCases (m := (y.word k).len) (fun j => ?_) (fun j => (h1 j).trans (hj j)) j
  exact congrArg Sum.isLeft (Fin.append_left (fun _ => (.inl (.inr false, 0) :
    Label (ι ⊕ Bool) κ 0)) (stepWallLabel ∘ (y.word k).word.label) j)

/-- The words on the wall with letters `e` have small coefficients or only letters of the bulk, if
and only if this holds for the words without the letters `e`. -/
theorem smallOnDefect_lift {y : StepFamily (Label ι κ 0) h R} :
    SmallOnDefect P (wallLift y) ↔ SmallOnDefect P y.core :=
  forall_congr' fun k => or_congr_right (wallLift_isLeft y k)

/-- The source has only a letter of the bulk. -/
theorem source_isLeft (j : ℂ) (k : (source ι κ R h t j).Index) (l) :
    (((source ι κ R h t j).word k).label l).isLeft := rfl

theorem SmallOnDefect.add_source {y : Family (Label (ι ⊕ Bool) κ 0) h R} (hy : SmallOnDefect P y)
    (j : ℂ) : SmallOnDefect P (y.add (source ι κ R h t j)) :=
  Sum.forall.mpr ⟨hy, fun k => .inr (source_isLeft j k)⟩

/-- The source has the total parity of a coupling on the wall. -/
theorem source_homogeneous {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t} (j : ℂ) :
    (source ι κ R h t j).Homogeneous (theory G.withStep.odd A 0) P (h+t) := by
  refine fun i => ⟨?_, ?_⟩
  · have h1 : JetWord.degree (theory G.withStep.odd A 0).odd ((source ι κ R h t j).word i) =
        (h+t).bodd.toNat := by
      rw [JetWord.degree, oddPlaces, Finset.card_filter]
      refine (Fin.sum_univ_one _).trans ?_
      change (if (h+t).bodd = true then 1 else 0) = _
      cases (h+t).bodd <;> rfl
    rw [h1]
    change (-1 : ℂ)^((h+t).bodd.toNat + 0) = _
    rw [add_zero, ← Nat.mod_two_of_bodd, ← neg_one_pow_eq_pow_mod_two]
  · change P.parity ((leafSign h t * j) • 1) = (-1 : ℂ)^0 • (leafSign h t * j) • (1 : R)
    rw [map_smul, map_one, pow_zero, one_smul]

end Defect.Intrinsic
end HTProof.Pairing
end
