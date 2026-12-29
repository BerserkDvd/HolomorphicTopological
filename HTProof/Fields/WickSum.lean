module

public import HTProof.Fields.QuadraticPairings
public import HTProof.Fields.WickComposition
public import HTProof.Fields.WickWeights

/-!
# The quadratic sum with the signs of two successive Wick contractions

Layer F, for statements D1 (section 5) and F1 (section 4) of `SPEC.md`. In the sum over the pairs of
successive matchings each contraction has its own Wick factor: the product of the pairings and the
sign of the reordering of the odd letters. The output of the first contraction is an input of the
second one, with an odd parameter in front of it (`nestedFactor`). The sum with these factors is
`wickSum`.

* `wickSum_eq`: it is the sum `nestedSum` of `QuadraticPairings.lean`, where the factor of a
  matching is the Wick factor of all its pairs.
* `wickSum_zero`: so it is zero modulo total derivatives.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph Koszul
open scoped Classical

variable {l n H T : ℕ} {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}
  (w : Fin l → Fin (n+1)) (s : Finset (Fin l)) (η : Edge l → ℂ)
  (L : Letters d l) (P : Jets (Fin l) H)

/-- The terms of the sum for a given set `B` of vertices of the first contraction. -/
noncomputable def wickBlock (T : ℕ) (hbar : A) (B : Finset (Fin (n+1))) : A :=
  ∑ a : Inside w B, ∑ b : Outside B a.val,
    if acceptsPair B H T (fun _ F => F.Laman H T) a b then
      let p := glue B ⟨a,b⟩
      hbar ^ loops B.card a.val.val.card *
        (hbar ^ loops (Bᶜ.card + 1) b.val.val.card *
          (nestedFactor s η B a b (H+T) • (freeLetters p L).realize
            (direct B (freeOwner p) (graph p) T (arrange p P))))
    else 0

/-- **The sum over the pairs of successive Wick contractions**, with the factors of each of them. -/
noncomputable def wickSum (T : ℕ) (hbar : A) : A :=
  ∑ B, wickBlock w s η L P T hbar B

/-- The sum `wickSum` is `nestedSum` with the Wick factor of all pairs of a matching, because the
product of the factors of the two contractions is this Wick factor times the sign of the quadratic
identities. -/
theorem wickSum_eq (hw : Parity s w (H+T)) (hp : PairParity s η (H+T)) (hbar : A) :
    wickSum w s η L P T hbar =
      nestedSum L (fun p : Matching w => algebraMap ℂ A (wickFactor s η p)) P T hbar := by
  unfold wickSum wickBlock nestedSum
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  split
  · dsimp only [pairValue]
    rw [direct_eq_compose, nestedFactor_eq s η B a b hw hp, mul_smul, ← Algebra.smul_def]
  · rfl

/-- **The quadratic sum with the signs of Wick's theorem is zero modulo total derivatives.** -/
theorem wickSum_zero (hd : 0 < H + T) (hw : Parity s w (H+T)) (hp : PairParity s η (H+T))
    (hbar : A) (hh : ∀ a, d.D a hbar = 0) :
    (Submodule.Quotient.mk (wickSum w s η L P T hbar) : A ⧸ outputDerivatives d) = 0 := by
  rw [wickSum_eq w s η L P hw hp]
  refine nestedSum_zero L _ P hd hbar hh ?_
  intro p a
  have h := derivative_const_pow hbar hh 0 a
  rw [pow_zero] at h
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

end HTProof.Pairing
