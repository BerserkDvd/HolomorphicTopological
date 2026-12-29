module

public import HTProof.Fields.DefectFiltration
public import HTProof.Fields.DefectOddInput
public import HTProof.Fields.WordFamily

/-!
# The order of an interaction and its longest words

Layer F, for statement D12 of `SPEC.md`. Let `I` be the ideal of the parameters, and let `z` be an
interaction with coefficients in `I^m`. The probes with `n` letters are zero on the words with
another number of letters (`Probe.sample_length`). So if they are zero on `z` modulo
`I^(m+1)`, the sum of the words of `z` with `n` letters has coefficients in `I^(m+1)`
(`shorter_presentation`). If this can be applied to the longest words of every presentation, then
`z` has coefficients in `I^(m+1)` (`order_of_longest`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul OddExtension Operator.PairingData
open scoped Classical

variable {ν : Type} {H T : ℕ} (F : PairingData ν H T)

namespace Defect.Oriented

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {d m : ℕ} {F}
  {z : F.SpaceAt P d}

/-- **One letter less.** Let the words of a presentation with coefficients in `I^m` have at most
`n+1` letters, up to words with coefficients in `I^(m+1)`. If the probes with `n+1` letters are zero
modulo `I^(m+1)`, there is a presentation with coefficients in `I^m` whose words have at most `n`
letters, up to words with coefficients in `I^(m+1)`. -/
theorem shorter_presentation {n : ℕ} (Z : Presentation F P d z) (hZ : ∀ i, Z.coeff i ∈ P.ideal^m)
    (hn : ∀ i, (Z.word i).len ≤ n+1 ∨ Z.coeff i ∈ P.ideal^(m+1))
    (h0 : ∀ p : Module.Dual ℂ R, (∀ x ∈ P.ideal^(m+1), p x = 0) → ∀ (a : Fin (n+1) → ν)
      (q : Fin (n+1) × Fin H → ℂ), Probe.sample F ⟨n, a⟩ q (parameterCoeff p z.val) = 0) :
    ∃ Z' : Presentation F P d z, (∀ i, Z'.coeff i ∈ P.ideal^m) ∧
      ∀ i, (Z'.word i).len ≤ n ∨ Z'.coeff i ∈ P.ideal^(m+1) := by
  -- the coefficients of the words with `n+1` letters
  let c i := if (Z.word i).len = n+1 then Z.coeff i else 0
  have hc {S : R → Prop} (h : S 0) (i) (hi : S (Z.coeff i)) : S (c i) := by
    simp only [c]
    split <;> assumption
  have ht (i) : P.parity (c i) = (-1 : ℂ)^Z.parity i • c i :=
    hc (S := fun x => P.parity x = (-1 : ℂ)^Z.parity i • x) (by simp) i (Z.homogeneous i)
  have h1 : F.present Z.word c ∈ couplings P.parity F.odd H (P.ideal^(m+1)) d := by
    refine ⟨(orderAt_iff P (m+1) _).mpr fun p hp => F.eq_zero_of_samples _ fun ⟨k, a⟩ q _ => ?_,
      (F.presented_mem P.parity (P.ideal^m) d ⟨_, _, _, _, c, Z.degree_eq,
        fun i => hc (zero_mem _) i (hZ i), ht, rfl⟩).2⟩
    have h2 (i) : Probe.sample F ⟨k, a⟩ q (parameterCoeff p (F.wordClass (Z.word i) ⊗ₜ[ℂ] c i)) =
        if k = n then Probe.sample F ⟨k, a⟩ q
          (parameterCoeff p (F.wordClass (Z.word i) ⊗ₜ[ℂ] Z.coeff i)) else 0 := by
      rw [parameterCoeff_tmul, parameterCoeff_tmul, map_smul, map_smul]
      by_cases hi : (Z.word i).len = k+1
      · by_cases hk : k = n <;> simp [c, hi, hk]
      · rw [show Probe.sample F ⟨k, a⟩ q (F.wordClass (Z.word i)) = 0 from
          Probe.sample_length F _ a (Z.word i).pos (Ne.symm hi) _ q, smul_zero, smul_zero, ite_self]
    rw [present, map_sum, map_sum]
    refine (Finset.sum_congr rfl fun i _ => h2 i).trans ?_
    split
    · rename_i hk
      subst hk
      rw [← h0 p hp a q, ← Z.presents, present, map_sum, map_sum]
      rfl
    · exact Finset.sum_const_zero
  -- the other words of `Z`, and a presentation of the sum of the words with `n+1` letters
  let f : Family ν H R := ⟨Z.Index, Z.finite, Z.word, Z.parity, Z.coeff - c⟩
  obtain ⟨X, hX⟩ := deep_presentation
    ⟨_, couplings_mono _ _ _ _ (Ideal.pow_le_self m.succ_ne_zero) h1⟩ h1
  have hf : f.Homogeneous F P d := fun i => ⟨Z.degree_eq i, by
    change P.parity (Z.coeff i - c i) = (-1 : ℂ)^Z.parity i • (Z.coeff i - c i)
    rw [map_sub, Z.homogeneous, ht, smul_sub]⟩
  refine ⟨Family.presentation (hf.add (Family.homogeneous_presentation X)) (Sum.forall.mpr
      ⟨fun i => sub_mem (Z.mem i) (hc (zero_mem _) i (Z.mem i)), X.mem⟩)
        ((f.value_add _).trans ?_),
    Sum.forall.mpr ⟨fun i => sub_mem (hZ i) (hc (zero_mem _) i (hZ i)),
      fun i => Ideal.pow_le_pow_right m.le_succ (hX i)⟩,
    Sum.forall.mpr ⟨fun i => ?_, fun i => .inr (hX i)⟩⟩
  · change F.present Z.word (Z.coeff - c) + F.present X.word X.coeff = z.val
    rw [X.presents, ← Z.presents]
    simp only [present, Pi.sub_apply, tmul_sub, Finset.sum_sub_distrib, sub_add_cancel]
  · change (Z.word i).len ≤ n ∨ Z.coeff i - c i ∈ P.ideal^(m+1)
    by_cases hi : (Z.word i).len = n+1
    · exact .inr (by simp [c, hi])
    · exact (hn i).imp (by omega) fun h => sub_mem h (hc (zero_mem _) i h)

/-- **The order from the longest words.** Let `Z` be a presentation with coefficients in `I^m`.
Suppose that the following holds for every such presentation and every `n`: if the words have at
most `n+1` letters, up to words with coefficients in `I^(m+1)`, then the probes with `n+1` letters
are zero modulo `I^(m+1)`. Then there is a presentation with coefficients in `I^(m+1)`. -/
theorem order_of_longest (Z : Presentation F P d z) (hZ : ∀ i, Z.coeff i ∈ P.ideal^m)
    (h0 : ∀ (n : ℕ) (Z : Presentation F P d z), (∀ i, Z.coeff i ∈ P.ideal^m) →
      (∀ i, (Z.word i).len ≤ n+1 ∨ Z.coeff i ∈ P.ideal^(m+1)) →
      ∀ p : Module.Dual ℂ R, (∀ x ∈ P.ideal^(m+1), p x = 0) → ∀ (a : Fin (n+1) → ν)
        (q : Fin (n+1) × Fin H → ℂ), Probe.sample F ⟨n, a⟩ q (parameterCoeff p z.val) = 0) :
    ∃ Z : Presentation F P d z, ∀ i, Z.coeff i ∈ P.ideal^(m+1) := by
  have h1 (n : ℕ) : ∀ Z : Presentation F P d z, (∀ i, Z.coeff i ∈ P.ideal^m) →
      (∀ i, (Z.word i).len ≤ n ∨ Z.coeff i ∈ P.ideal^(m+1)) →
      ∃ Z : Presentation F P d z, ∀ i, Z.coeff i ∈ P.ideal^(m+1) := by
    induction n with
    | zero =>
      exact fun Z _ hn => ⟨Z, fun i => (hn i).resolve_left (Nat.not_le.mpr (Z.word i).pos)⟩
    | succ n ih =>
      intro Z hZ hn
      obtain ⟨Z', h2, h3⟩ := shorter_presentation Z hZ hn (h0 n Z hZ hn)
      exact ih Z' h2 h3
  exact h1 (Finset.univ.sup fun i => (Z.word i).len) Z hZ fun i =>
    .inl (Finset.le_sup (f := fun i => (Z.word i).len) (Finset.mem_univ i))

end Defect.Oriented
end HTProof.Pairing
end
