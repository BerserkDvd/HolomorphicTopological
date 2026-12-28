module

public import HTProof.Fields.QuantumJetChain
public import HTProof.Fields.Wall.StepEvaluation
public import HTProof.Fields.WordFamily

/-!
# Presentations of couplings by words of a given kind

Layer F, for statement D13 of `SPEC.md`. Let a small coupling be a sum of words of some kind with
coefficients in the ideal of the parameters (`smallSpan`). Then it is presented by a finite family
of such words with homogeneous small coefficients (`exists_family`).

In a theory with additional letters `e` and `f` every word without `f` is, up to the order of the
letters, a word of the given theory with letters `e` in front of it, or it has only letters `e`
(`StepLabels.wordClass_mem`). So a small coupling without the letter `f` is presented by a
`StepFamily` and a family of words with only letters `e` (`StepLabels.exists_stepFamily`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Koszul Operator TensorProduct JetWord OddExtension
open scoped Classical

section General

variable {μ R : Type} {H T d : ℕ} [Ring R] [Algebra ℂ R] {F : PairingData μ H T}
  {P : Parameters R} {𝒲 : Set (JetWord μ H)}

variable (F P 𝒲) in
/-- The sums of words of the kind `𝒲` with coefficients in the ideal of the parameters. -/
def smallSpan : Submodule ℂ (In F.odd H ⊗[ℂ] R) :=
  Submodule.span ℂ {y | ∃ w ∈ 𝒲, ∃ r ∈ P.ideal, F.wordClass w ⊗ₜ[ℂ] r = y}

theorem tmul_mem_smallSpan {x : In F.odd H} (hx : x ∈ Submodule.span ℂ (F.wordClass '' 𝒲)) {r : R}
    (hr : r ∈ P.ideal) : x ⊗ₜ[ℂ] r ∈ smallSpan F P 𝒲 := by
  have h1 : Submodule.span ℂ (F.wordClass '' 𝒲) ≤
      (smallSpan F P 𝒲).comap ((TensorProduct.mk ℂ _ R).flip r) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨w, hw, rfl⟩
      exact Submodule.subset_span ⟨w, hw, r, hr, rfl⟩)
  exact h1 hx

theorem value_mem_smallSpan {f : Family μ H R} (h1 : ∀ k, f.word k ∈ 𝒲) (h2 : f.Small P) :
    f.value F ∈ smallSpan F P 𝒲 :=
  Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨_, h1 k, _, h2 k, rfl⟩

/-- The sums of words of the kind `𝒲` over the parameters with a new odd parameter. -/
theorem smallSpan_base {x : In F.odd H ⊗[ℂ] R} (hx : x ∈ smallSpan F P 𝒲) :
    (base P.parity).toLinearMap.lTensor _ x ∈ smallSpan F P.extend 𝒲 := by
  have h1 : smallSpan F P 𝒲 ≤ (smallSpan F P.extend 𝒲).comap
      ((base P.parity).toLinearMap.lTensor (In F.odd H)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, r, hr, rfl⟩
    exact Submodule.subset_span ⟨w, hw, _, (Quantum.inclusion P).ideal r hr, rfl⟩
  exact h1 hx

/-- The multiple of a sum of words by the new odd parameter. -/
theorem smallSpan_theta {x : In F.odd H ⊗[ℂ] R} (hx : x ∈ smallSpan F P 𝒲) :
    F.moveTheta P x ∈ smallSpan F P.extend 𝒲 := by
  have h1 : smallSpan F P 𝒲 ≤ (smallSpan F P.extend 𝒲).comap (F.moveTheta P) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, r, -, rfl⟩
    have h2 : F.moveTheta P (F.wordClass w ⊗ₜ[ℂ] r) =
        (-1 : ℂ)^degree F.odd w • F.wordClass w ⊗ₜ[ℂ] (gen P.parity * base P.parity r) := by
      rw [PairingData.moveTheta, TensorProduct.map_tmul, PairingData.wordClass, F.reflect_class,
        smul_tmul']
      rfl
    change F.moveTheta P (F.wordClass w ⊗ₜ[ℂ] r) ∈ smallSpan F P.extend 𝒲
    rw [h2]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, _, ?_, rfl⟩)
    change body P.parity (gen P.parity * base P.parity r) ∈ P.ideal
    rw [body_mul, ← pair_gen, body_pair, zero_mul]
    exact zero_mem _
  exact h1 hx

variable (F P) in
/-- **A small coupling which is a sum of words of the kind `𝒲` is presented by such words.** -/
theorem exists_family {x : In F.odd H ⊗[ℂ] R} (h1 : x ∈ couplings P.parity F.odd H P.ideal d)
    (h2 : x ∈ smallSpan F P 𝒲) : ∃ f : Family μ H R, (∀ k, f.word k ∈ 𝒲) ∧
      f.Homogeneous F P d ∧ f.Small P ∧ f.value F = x := by
  obtain ⟨n, z, g, rfl⟩ := Submodule.mem_span_set'.mp h2
  choose w hw r hr hx using fun k => (g k).prop
  -- the projections of the coefficients to the right parity
  let l (k : Fin n) := d + degree F.odd (w k)
  let r' (k : Fin n) : R := r k + (-1 : ℂ)^l k • P.parity (r k)
  refine ⟨⟨Fin n, inferInstance, w, l, fun k => (2⁻¹ * z k) • r' k⟩, hw, fun k => ⟨?_, ?_⟩,
    fun k => (P.ideal.restrictScalars ℂ).smul_mem _ (add_mem (hr k)
      ((P.ideal.restrictScalars ℂ).smul_mem _ (P.stable _ (hr k)))), ?_⟩
  · change (-1 : ℂ)^(degree F.odd (w k) + (d + degree F.odd (w k))) = _
    rw [add_left_comm, pow_add, pow_add _ (degree F.odd (w k)), negOne_sq, mul_one]
  · change P.parity ((2⁻¹ * z k) • r' k) = (-1 : ℂ)^l k • (2⁻¹ * z k) • r' k
    rw [map_smul, smul_comm]
    refine congrArg _ ?_
    rw [map_add, map_smul, P.invol, smul_add, smul_smul, negOne_sq, one_smul, add_comm]
  · change ∑ k, F.wordClass (w k) ⊗ₜ[ℂ] ((2⁻¹ * z k) • r' k) = _
    rw [← inv_smul_smul₀ (two_ne_zero' ℂ) (∑ k, z k • (g k).val),
      ← F.paritySum_coupling P.parity P.ideal d h1, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, ← hx k, F.paritySum_tmul, smul_smul, ← tmul_smul]

end General

namespace StepLabels

variable {μ ν R : Type} {H T d : ℕ} [Ring R] [Algebra ℂ R] {F : PairingData μ H T}
  {G : PairingData ν H T} {c : μ → ν ⊕ Bool} {i : ν → μ} {e : μ}

/-- The words without the letter `f`. -/
def partnerFree (c : μ → ν ⊕ Bool) (H : ℕ) : Set (JetWord μ H) :=
  {x | ∀ j, c (x.label j) ≠ .inr true}

/-- The words of the given theory with letters `e` in front, and the words with only letters `e`. -/
def sortedWords (i : ν → μ) (e : μ) (H : ℕ) : Set (JetWord μ H) :=
  {x | (∃ w : StepWord ν H, x = w.toWord i e) ∨ ∀ j, x.label j = e}

variable (hc : StepLabels F G c i e)

include hc

/-- A product of letters `e` commutes with every letter. -/
theorem even_commute {k : ℕ} (q : Fin k → Fin H → ℕ) (m : μ) (p : Fin H → ℕ) :
    jet F.odd m p * product F.odd (fun _ => e) q =
      product F.odd (fun _ => e) q * jet F.odd m p := by
  induction k with
  | zero => exact (mul_one _).trans (one_mul _).symm
  | succ k ih =>
    have h1 : jet F.odd m p * jet F.odd e (q 0) = jet F.odd e (q 0) * jet F.odd m p := by
      rw [Operator.commute, exchange, hc.even]
      simp
    have h2 : product F.odd (fun _ : Fin (k+1) => e) q =
        jet F.odd e (q 0) * product F.odd (fun _ => e) (q ∘ Fin.succ) := rfl
    rw [h2, ← mul_assoc, h1, mul_assoc, ih, mul_assoc]

/-- In a product of letters without `f` the letters `e` can be put in front. -/
theorem product_sorted {k : ℕ} (a : Fin k → μ) (ha : ∀ j, c (a j) ≠ .inr true)
    (p : Fin k → Fin H → ℕ) : ∃ (l : ℕ) (q : Fin l → Fin H → ℕ) (n : ℕ) (b : Fin n → ν)
      (r : Fin n → Fin H → ℕ), product F.odd a p =
        product F.odd (fun _ => e) q * product F.odd (i ∘ b) r := by
  induction k with
  | zero => exact ⟨0, Fin.elim0, 0, Fin.elim0, Fin.elim0, (mul_one _).symm⟩
  | succ k ih =>
    obtain ⟨l, q, n, b, r, h1⟩ := ih (a ∘ Fin.succ) (fun j => ha j.succ) (p ∘ Fin.succ)
    rw [product_succ, h1]
    rcases h : c (a 0) with m | _ | _
    · refine ⟨l, q, n+1, Fin.cons m b, Fin.cons (p 0) r, ?_⟩
      rw [← mul_assoc, hc.even_commute, mul_assoc, ← hc.of_old _ m h]
      rfl
    · refine ⟨l+1, Fin.cons (p 0) q, n, b, r, ?_⟩
      rw [← mul_assoc, hc.of_new _ h]
      rfl
    · exact (ha 0 h).elim

/-- **Every word without the letter `f` is a sum of words with the letters `e` in front**, up to
total derivatives and constants. -/
theorem wordClass_mem {x : JetWord μ H} (hx : x ∈ partnerFree c H) :
    F.wordClass x ∈ Submodule.span ℂ (F.wordClass '' sortedWords (ν := ν) i e H) := by
  rw [F.wordClass_eq, Operator.PairingData.operator]
  generalize tensorJets x.jet = P
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add]; exact add_mem hP hQ
  | monomial p z =>
    rw [Letters.realize_monomial, map_smul]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨l, q, n, b, r, h1⟩ := hc.product_sorted x.label hx fun j a => p (j, a)
    refine (congrArg (F.localClass · ∈ _) h1).mpr ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine (congrArg (F.localClass · ∈ _) (mul_one _)).mpr ?_
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [F.localClass_empty rfl]
        exact Submodule.zero_mem _
      · rw [← F.localClass_word hl]
        exact Submodule.subset_span ⟨_, .inr fun _ => rfl, rfl⟩
    · let w : StepWord ν H := ⟨l, fun j => orders (q j), ⟨n, hn, b, fun j => orders (r j)⟩⟩
      refine Submodule.subset_span ⟨w.toWord i e, .inl ⟨w, rfl⟩, ?_⟩
      have h2 : (w.toWord i e).jet = fun j => orders (Fin.append q r j) := funext fun j => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · exact (Fin.append_left _ _ j).trans (congrArg orders (Fin.append_left q r j).symm)
        · exact (Fin.append_right _ _ j).trans (congrArg orders (Fin.append_right q r j).symm)
      have h3 : product F.odd (Fin.append (fun _ => e) (i ∘ b)) (Fin.append q r) =
          product F.odd (fun _ => e) q * product F.odd (i ∘ b) r := by
        rw [Operator.product, orderedProduct_append]
        simp only [Fin.append_left, Fin.append_right]
        rfl
      rw [← h3, ← F.localClass_word (n := l+n) (w.toWord i e).pos]
      exact congrArg (fun u => F.wordClass ⟨l+n, (w.toWord i e).pos, _, u⟩) h2

/-- The words with letters `e` in front of words of the given theory do not contain `f`. -/
theorem toWord_partnerFree (w : StepWord ν H) : w.toWord i e ∈ partnerFree c H := by
  intro l
  change c (Fin.append (fun _ : Fin w.len => e) (i ∘ w.word.label) l) ≠ _
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · rw [Fin.append_left, hc.new]
    exact fun h => Bool.false_ne_true (Sum.inr.inj h)
  · rw [Fin.append_right, Function.comp_apply, hc.old]
    exact Sum.inl_ne_inr

/-- **Presentation of a small coupling without the letter `f`** by words of the given theory with
letters `e` in front, and words with only letters `e`. -/
theorem exists_stepFamily (P : Parameters R) {x : In F.odd H ⊗[ℂ] R}
    (h1 : x ∈ couplings P.parity F.odd H P.ideal d) (h2 : x ∈ smallSpan F P (partnerFree c H)) :
    ∃ (b : StepFamily ν H R) (u : Family μ H R),
      (b.lift i e).Homogeneous F P d ∧ (b.lift i e).Small P ∧
      u.Homogeneous F P d ∧ u.Small P ∧ (∀ k j, (u.word k).label j = e) ∧
      (b.lift i e).value F + u.value F = x := by
  have h0 : smallSpan F P (partnerFree c H) ≤ smallSpan F P (sortedWords (ν := ν) i e H) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨w, hw, r, hr, rfl⟩
      exact tmul_mem_smallSpan (hc.wordClass_mem hw) hr)
  obtain ⟨f, hf, h3, h4, h5⟩ := exists_family F P h1 (h0 h2)
  let S := {k // ∃ w : StepWord ν H, f.word k = w.toWord i e}
  let S' := {k // ¬ ∃ w : StepWord ν H, f.word k = w.toWord i e}
  choose w hw using fun k : S => k.prop
  let b : StepFamily ν H R :=
    ⟨S, inferInstance, w, fun k => f.parity k.val, fun k => f.coeff k.val⟩
  let u : Family μ H R := ⟨S', inferInstance, fun k => f.word k.val, fun k => f.parity k.val,
    fun k => f.coeff k.val⟩
  refine ⟨b, u, fun k => ⟨?_, (h3 k.val).2⟩, fun k => h4 k.val, fun k => h3 k.val,
    fun k => h4 k.val, fun k => (hf k.val).resolve_left k.prop, ?_⟩
  · have h6 := (h3 k.val).1
    rwa [hw k] at h6
  · rw [← h5]
    refine Eq.trans (congrArg (· + _) ?_) (Fintype.sum_subtype_add_sum_subtype
      (fun k => ∃ w : StepWord ν H, f.word k = w.toWord i e)
        fun k => F.wordClass (f.word k) ⊗ₜ[ℂ] f.coeff k)
    exact Finset.sum_congr rfl fun k _ => congrArg (fun y => F.wordClass y ⊗ₜ[ℂ] f.coeff k.val)
      (hw k).symm

end StepLabels

end HTProof.Pairing
end
