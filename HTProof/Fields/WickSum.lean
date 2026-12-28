module

public import HTProof.Fields.WickWeights
public import HTProof.Fields.WickComposition

/-!
# The quadratic sum with the two Wick factors

Statement D1 on ordered letters. Each marked block carries its own
inner and outer pairing factors. The Koszul sign is evaluated on the
two lists used by these contractions, including the odd parameter.
The expression has zero class modulo total derivatives.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph Koszul
open scoped Classical

variable {l n H T : ℕ} {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}
  (w : Fin l → Fin (n+1)) (s : Finset (Fin l)) (η : Edge l → ℂ)
  (L : Letters d l) (P : Jets (Fin l) H)

noncomputable def wickBlock (T : ℕ) (hbar : A) (B : Finset (Fin (n+1))) : A :=
  ∑ a : Inside w B, ∑ b : Outside B a.val,
    if acceptsPair B H T (fun _ F => F.Laman H T) a b then
      let p := glue B ⟨a,b⟩
      hbar ^ loops B.card a.val.val.card *
        (hbar ^ loops (Bᶜ.card + 1) b.val.val.card *
          (nestedFactor s η B a b (H+T) • (freeLetters p L).realize
            (direct B (freeOwner p) (graph p) T (arrange p P))))
    else 0

noncomputable def wickSum (T : ℕ) (hbar : A) : A :=
  ∑ B, wickBlock w s η L P T hbar B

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
