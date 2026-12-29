module

public import HTProof.Fields.FiniteCoupling
public import HTProof.Fields.Wall.StepEvaluation

/-!
# Presentations by words with one monomial for each letter

Layer F, for statements D12, D13 and D21 of `SPEC.md`. In a word of jets the jet of each letter is a
polynomial in the derivatives. A word is the sum of words in which these polynomials are monomials
(`wordClass_expand`). So every coupling on a defect is presented by a family of words with one
monomial for each letter (`Family.monomials`, `Presents.monomials`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul JetWord
open scoped Classical

/-- **A word is a sum of words with one monomial in the derivatives for each letter.** -/
theorem Operator.PairingData.wordClass_expand {ν : Type} {H T : ℕ} (F : PairingData ν H T)
    (x : JetWord ν H) : F.wordClass x = ∑ d ∈ (tensorJets x.jet).support,
      (tensorJets x.jet).coeff d •
        F.wordClass ⟨x.len, x.pos, x.label, fun j => orders fun c => d (j, c)⟩ := by
  rw [F.wordClass_eq, Operator.PairingData.operator]
  conv_lhs => rw [(tensorJets x.jet).as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Letters.realize_monomial, map_smul, F.localClass_word x.pos]
  rfl

/-- The words of a family, expanded into words with one monomial for each letter. -/
def Family.monomials {ν R : Type} {H : ℕ} [Ring R] [Algebra ℂ R] (y : Family ν H R) :
    Family ν H R where
  Index := Σ k : y.Index, (tensorJets (y.word k).jet).support
  finite := inferInstance
  word i := ⟨(y.word i.1).len, (y.word i.1).pos, (y.word i.1).label,
    fun j => orders fun c => i.2.val (j, c)⟩
  parity i := y.parity i.1
  coeff i := (tensorJets (y.word i.1).jet).coeff i.2.val • y.coeff i.1

namespace Defect.Intrinsic

variable {ι κ R : Type} {h t r s : ℕ} [Ring R] [Algebra ℂ R] {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- The expanded family presents the same coupling. -/
theorem Presents.monomials {y : Family (Label ι κ r) h R} {δ : Local G.odd A r ⊗[ℂ] R}
    (hy : Presents G A P y δ) : Presents G A P y.monomials δ where
  homogeneous i := ⟨(hy.homogeneous i.1).1, by
    change P.parity ((tensorJets (y.word i.1).jet).coeff i.2.val • y.coeff i.1) =
      (-1 : ℂ)^y.parity i.1 • (tensorJets (y.word i.1).jet).coeff i.2.val • y.coeff i.1
    rw [map_smul, (hy.homogeneous i.1).2, smul_comm]⟩
  small i := (hy.small i.1).imp_left ((P.ideal.restrictScalars ℂ).smul_mem _)
  value_eq := by
    refine Eq.trans ?_ hy.value_eq
    refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun k _ => ?_)
    have h1 := congrArg (· ⊗ₜ[ℂ] y.coeff k) ((theory G.odd A r).wordClass_expand (y.word k))
    rw [sum_tmul, ← Finset.sum_coe_sort] at h1
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) h1.symm
    rw [smul_tmul]
    rfl

end Defect.Intrinsic

end HTProof.Pairing
end
