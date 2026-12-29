module

public import HTProof.Fields.PlaneWaveLifts
public import HTProof.Fields.Wall.StepFamilies
public import HTProof.Fields.Wall.StepPresentations
public import HTProof.Fields.Wall.StepVectorField

/-!
# The letter `e` in front of a local operator

Layer F, for statement D13 of `SPEC.md`. The product `e O` of the additional letter `e` and an
operator `O` of the given theory is not defined modulo total derivatives, because
`e ∂O = ∂(e O) - (∂e) O`. If `O` changes by a total derivative, the class of `e O` changes by words
with a derivative of `e` (`StepLabels.letter_totals`). So for two families of words which present
the same interaction, the sums of the words with a letter `e` in front differ by such words
(`StepLabels.letter_sub`). For constant `e` these are zero.

Two families `b₀` and `b₁` of bulk words, for the two sides of the wall, are combined in the family
`steps b₀ b₁` for the density `b₀ - e b₀ + e b₁`: the additional letter `e` stands for the function
which is zero below the wall and one above it. If other words present the same two interactions, the
interaction with this density changes by words with a derivative of `e` (`exists_slope`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Koszul Operator TensorProduct JetWord
open scoped Classical

/-- The word `x` with the letter `P(∂) e` in front of it. -/
def oneLetter {ν : Type} {H : ℕ} (P : MvPolynomial (Fin H) ℂ) (x : JetWord ν H) : StepWord ν H :=
  ⟨1, fun _ => P, x⟩

theorem oneLetter_value {ν : Type} {H : ℕ} (P : MvPolynomial (Fin H) ℂ) (x : JetWord ν H) (z : ℂ) :
    (oneLetter P x).value z = constantCoeff P * z := Fin.prod_univ_one _

/-- The words of a family of the given theory with the letter `z e` in front, for a complex number
`z`. -/
def StepFamily.letter {ν R : Type} {H : ℕ} (z : ℂ) (b : Family ν H R) : StepFamily ν H R :=
  ⟨b.Index, b.finite, fun k => oneLetter (MvPolynomial.C z) (b.word k), b.parity, b.coeff⟩

/-! ### Products with the letter `e` -/

namespace StepLabels

variable {μ ν R : Type} {H T d : ℕ} [Ring R] [Algebra ℂ R] {F : PairingData μ H T}
  {G : PairingData ν H T} {c : μ → ν ⊕ Bool} {i : ν → μ} {e : μ}

/-- The words with one letter `P(∂) e` in front, where `P` has no constant term. For constant `e`
they are zero. -/
def slopeWords (i : ν → μ) (e : μ) (H : ℕ) : Set (JetWord μ H) :=
  {x | ∃ (P : MvPolynomial (Fin H) ℂ) (w : JetWord ν H), constantCoeff P = 0 ∧
    x = (oneLetter P w).toWord i e}

variable (hc : StepLabels F G c i e)

include hc

/-- The class of the product of a jet of `e` and an operator of the given theory. -/
def letterClass (p : Fin H → ℕ) : Alg G.odd H →ₗ[ℂ] In F.odd H :=
  F.localClass.comp ((LinearMap.mulLeft ℂ (jet F.odd e p)).comp
    (mapLetters hc.odd_old).toLinearMap)

theorem letterClass_word (p : Fin H → ℕ) (w : JetWord ν H) :
    hc.letterClass p (G.operator w) = F.wordClass ((oneLetter (orders p) w).toWord i e) := by
  rw [F.wordClass_eq, hc.operator_toWord]
  refine congrArg F.localClass (congrArg (· * mapLetters hc.odd_old (G.operator w)) ?_)
  exact (mul_one _).symm.trans (F.realize_product (fun _ : Fin 1 => e) (fun _ => p)).symm

/-- The class of `(∂_a e) O`, for an operator `O` of the given theory. -/
theorem slope_mem (a : Fin H) (x : Alg G.odd H) : hc.letterClass (Pi.single a 1) x ∈
    Submodule.span ℂ (F.wordClass '' slopeWords (ν := ν) i e H) := by
  have h1 : wordSpan (H := H) G.odd (fun _ _ => True) ≤
      (Submodule.span ℂ (F.wordClass '' slopeWords (ν := ν) i e H)).comap
        (hc.letterClass (Pi.single a 1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, b, r, -, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have h2 : hc.letterClass (Pi.single a 1) (Operator.product G.odd b r) =
          F.localClass ((derivatives F.odd H).D a (jet F.odd e 0)) := by
        change F.localClass (jet F.odd e (Pi.single a 1) * mapLetters hc.odd_old 1) = _
        rw [map_one, mul_one, step, zero_add]
      rw [h2, F.localClass_derivative]
      exact Submodule.zero_mem _
    · let w : JetWord ν H := ⟨l, hl, b, fun j => orders (r j)⟩
      rw [← show G.operator w = Operator.product G.odd b r from G.realize_product b r,
        hc.letterClass_word]
      refine Submodule.subset_span ⟨_, ⟨orders (Pi.single a 1), w, ?_, rfl⟩, rfl⟩
      rw [orders, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      rw [Pi.single_eq_same, pow_one, constantCoeff_X]
  exact h1 (mem_wordSpan G.odd x)

/-- **If an operator changes by a total derivative**, its product with `e` changes by words with a
derivative of `e`. -/
theorem letter_totals {x : Op G.odd H} (hx : x ∈ totalsOp G.odd H) :
    hc.letterClass 0 x.val ∈ Submodule.span ℂ (F.wordClass '' slopeWords (ν := ν) i e H) := by
  have h1 : totalsOp G.odd H ≤ (Submodule.span ℂ (F.wordClass '' slopeWords (ν := ν) i e H)).comap
      ((hc.letterClass 0).comp (positive G.odd H).subtype) := by
    refine iSup_le fun a => ?_
    rintro _ ⟨y, rfl⟩
    have h2 : jet F.odd e 0 * (derivatives F.odd H).D a (mapLetters hc.odd_old y.val) =
        (derivatives F.odd H).D a (jet F.odd e 0 * mapLetters hc.odd_old y.val) -
          jet F.odd e (Pi.single a 1) * mapLetters hc.odd_old y.val := by
      rw [Derivatives.leibniz, step, zero_add, add_sub_cancel_left]
    change F.localClass (jet F.odd e 0 * mapLetters hc.odd_old ((derivatives G.odd H).D a y.val)) ∈
      Submodule.span ℂ (F.wordClass '' slopeWords (ν := ν) i e H)
    rw [mapLetters_derivative, h2, map_sub, F.localClass_derivative, zero_sub]
    exact Submodule.neg_mem _ (hc.slope_mem a y.val)
  exact h1 hx

/-- The value of the words with the letter `z e` in front. -/
theorem letter_value (z : ℂ) (b : Family ν H R) : ((StepFamily.letter z b).lift i e).value F =
    z • ∑ k, hc.letterClass 0 (G.operator (b.word k)) ⊗ₜ[ℂ] b.coeff k := by
  have h1 : tensorJets (fun _ : Fin 1 => (MvPolynomial.C z : MvPolynomial (Fin H) ℂ)) =
      z • tensorJets (fun _ : Fin 1 => orders (0 : Fin H → ℕ)) := by
    rw [orders_zero, tensorJets, tensorJets, Fin.prod_univ_one, Fin.prod_univ_one, map_one,
      MvPolynomial.smul_eq_C_mul, mul_one]
    exact rename_C _ _
  have h2 (w : JetWord ν H) : F.wordClass ((oneLetter (MvPolynomial.C z) w).toWord i e) =
      z • hc.letterClass 0 (G.operator w) := by
    rw [F.wordClass_eq, hc.operator_toWord, letterClass, LinearMap.comp_apply, ← map_smul]
    refine congrArg F.localClass ((congrArg (· * _) ?_).trans (smul_mul_assoc z _ _))
    refine (congrArg _ h1).trans ((map_smul _ _ _).trans (congrArg (z • ·) ?_))
    exact (F.realize_product (fun _ : Fin 1 => e) (fun _ => 0)).trans (mul_one _)
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => (congrArg (· ⊗ₜ[ℂ] b.coeff k) (h2 (b.word k))).trans
    (smul_tmul' _ _ _).symm

/-- **The sums of words with a letter `e` in front** differ by words with a derivative of `e`, if
the sums of the words are equal as interactions. -/
theorem letter_sub {P : Parameters R} {b b' : Family ν H R} (hb : b.Small P) (hb' : b'.Small P)
    (h : b.value G = b'.value G) :
    ∑ k, hc.letterClass 0 (G.operator (b.word k)) ⊗ₜ[ℂ] b.coeff k -
        ∑ k, hc.letterClass 0 (G.operator (b'.word k)) ⊗ₜ[ℂ] b'.coeff k ∈
      smallSpan F P (slopeWords (ν := ν) i e H) := by
  -- a linear choice of representatives
  obtain ⟨s, hs⟩ := (totalsOp G.odd H).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (totalsOp G.odd H).mkQ_surjective)
  let u : In G.odd H →ₗ[ℂ] In F.odd H :=
    (hc.letterClass 0).comp ((positive G.odd H).subtype.comp s)
  have h1 (w : JetWord ν H) : hc.letterClass 0 (G.operator w) - u (G.wordClass w) ∈
      Submodule.span ℂ (F.wordClass '' slopeWords (ν := ν) i e H) := by
    let x : Op G.odd H := remove G.odd H (G.operator w) - s (G.wordClass w)
    have h3 := hc.letter_totals (x := x) (by
      rw [← Submodule.ker_mkQ (totalsOp G.odd H), LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun hs (G.wordClass w)).symm)
    have h4 : constant G.odd H (G.operator w) = 0 :=
      Wave.Lift.constant_realize w.pos _
    rwa [show x.val = G.operator w - (s (G.wordClass w)).val by
      change (remove G.odd H (G.operator w)).val - _ = _
      rw [remove_val, h4, map_zero, sub_zero], map_sub] at h3
  have h2 {b : Family ν H R} (hb : b.Small P) :
      ∑ k, hc.letterClass 0 (G.operator (b.word k)) ⊗ₜ[ℂ] b.coeff k -
        u.rTensor R (b.value G) ∈ smallSpan F P (slopeWords (ν := ν) i e H) := by
    have h3 : u.rTensor R (b.value G) = ∑ k, u (G.wordClass (b.word k)) ⊗ₜ[ℂ] b.coeff k :=
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => LinearMap.rTensor_tmul _ _ _ _)
    rw [h3, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← sub_tmul]
    exact tmul_mem_smallSpan (h1 _) (hb k)
  have h3 := Submodule.sub_mem _ (h2 hb) (h2 hb')
  rwa [h, sub_sub_sub_cancel_right] at h3

end StepLabels

/-! ### Two bulk couplings as one coupling with the letter `e` -/

namespace Defect.Intrinsic.Wall

variable {ι R : Type} [Ring R] [Algebra ℂ R] {h t : ℕ} {P : Parameters R}
  {G : PairingData ι (h+0) (t+1)} (b₀ b₁ : Family ι (h+0) R)

/-- **The family of words for the density `b₀ - e b₀ + e b₁`.** For `e = 0` it is `b₀`, and for
`e = 1` it is `b₁`. -/
def steps : StepFamily ι (h+0) R :=
  (StepFamily.plain b₀).add ((StepFamily.letter (-1) b₀).add (StepFamily.letter 1 b₁))

/-- The value of the family for `e = z`. -/
theorem steps_coreAt_value (z : ℂ) : ((steps b₀ b₁).coreAt z).value G =
    b₀.value G + (-z • b₀.value G + z • b₁.value G) := by
  have h1 (w : ℂ) (b : Family ι (h+0) R) :
      ((StepFamily.letter w b).coreAt z).value G = (w*z) • b.value G := by
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (Finset.smul_sum).symm
    have h2 : ((StepFamily.letter w b).word k).value z = w * z :=
      (oneLetter_value _ _ z).trans (by rw [constantCoeff_C])
    exact (congrArg (fun a : ℂ => G.wordClass (b.word k) ⊗ₜ[ℂ] (a • b.coeff k)) h2).trans
      (tmul_smul _ _ _)
  refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_
    ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_ ?_)))
  · exact congrArg (Family.value G) (StepFamily.plain_coreAt b₀ z)
  · exact (h1 (-1) b₀).trans (by rw [neg_one_mul])
  · exact (h1 1 b₁).trans (by rw [one_mul])

variable {b₀ b₁} (h0 : b₀.Homogeneous G P (h+0+(t+1))) (h1 : b₁.Homogeneous G P (h+0+(t+1)))
  (s0 : b₀.Small P) (s1 : b₁.Small P)

include h0 in
theorem letter_homogeneous (z : ℂ) :
    (bulkLift (StepFamily.letter z b₀)).Homogeneous G.withStep P (h+0+(t+1)) :=
  (bulkLabels G).homogeneous_lift.mpr h0

include h0 h1 in
theorem steps_homogeneous : (bulkLift (steps b₀ b₁)).Homogeneous G.withStep P (h+0+(t+1)) :=
  StepFamily.homogeneous_add (StepFamily.plain_homogeneous (bulkLabels G) h0)
    (StepFamily.homogeneous_add (letter_homogeneous h0 _) (letter_homogeneous h1 _))

include s0 s1 in
theorem steps_small : (bulkLift (steps b₀ b₁)).Small P :=
  Sum.forall.mpr ⟨s0, Sum.forall.mpr ⟨s0, s1⟩⟩

include h0 h1 s0 s1 in
/-- **The families for two presentations of the same interactions** differ by words with a
derivative of `e`. -/
theorem exists_slope {b₀' b₁' : Family ι (h+0) R} (h0' : b₀'.Homogeneous G P (h+0+(t+1)))
    (h1' : b₁'.Homogeneous G P (h+0+(t+1))) (s0' : b₀'.Small P) (s1' : b₁'.Small P)
    (v0 : b₀.value G = b₀'.value G) (v1 : b₁.value G = b₁'.value G) :
    ∃ D : StepFamily ι (h+0) R, (bulkLift D).Homogeneous G.withStep P (h+0+(t+1)) ∧
      (bulkLift D).Small P ∧ (∀ k z, (D.word k).value z = 0) ∧
        (bulkLift (steps b₀ b₁)).value G.withStep =
          (bulkLift ((steps b₀' b₁').add D)).value G.withStep := by
  have hv (b₀ b₁ : Family ι (h+0) R) : (bulkLift (steps b₀ b₁)).value G.withStep = _ :=
    (StepFamily.value_lift_add _ _ _ _ _).trans (congrArg₂ (· + ·) ((bulkLabels G).plain_value b₀)
      ((StepFamily.value_lift_add _ _ _ _ _).trans (congrArg₂ (· + ·)
        ((bulkLabels G).letter_value (-1) b₀) ((bulkLabels G).letter_value 1 b₁))))
  let x := (bulkLift (steps b₀ b₁)).value G.withStep - (bulkLift (steps b₀' b₁')).value G.withStep
  have p1 : x ∈ couplings P.parity G.withStep.odd (h+0) P.ideal (h+0+(t+1)) :=
    Submodule.sub_mem _ (Family.value_mem (steps_homogeneous h0 h1) (steps_small s0 s1))
      (Family.value_mem (steps_homogeneous h0' h1') (steps_small s0' s1'))
  have p2 : x ∈ smallSpan G.withStep P
      (StepLabels.slopeWords (ν := ι) .inl (.inr false) (h+0)) := by
    refine (?_ : _ = x) ▸ Submodule.sub_mem _ ((bulkLabels G).letter_sub s1 s1' v1)
      ((bulkLabels G).letter_sub s0 s0' v0)
    change _ = (bulkLift (steps b₀ b₁)).value G.withStep -
      (bulkLift (steps b₀' b₁')).value G.withStep
    rw [hv, hv, v0]
    module
  obtain ⟨f, hf, f1, f2, f3⟩ := exists_family G.withStep P p1 p2
  choose Q w hQ hw using hf
  let D : StepFamily ι (h+0) R :=
    ⟨f.Index, f.finite, fun k => oneLetter (Q k) (w k), f.parity, f.coeff⟩
  have hD : bulkLift D = f :=
    congrArg (fun u => Family.mk f.Index f.finite u f.parity f.coeff) (funext fun k => (hw k).symm)
  refine ⟨D, hD ▸ f1, hD ▸ f2, fun k z => ?_, ?_⟩
  · exact (oneLetter_value _ _ z).trans (by rw [hQ k, zero_mul])
  · refine Eq.trans ?_ (StepFamily.value_lift_add _ _ _ _ _).symm
    change _ = _ + (bulkLift D).value G.withStep
    rw [hD, f3]
    exact (add_sub_cancel _ _).symm

end Defect.Intrinsic.Wall

end HTProof.Pairing
end
