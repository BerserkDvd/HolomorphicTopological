module

public import HTProof.Fields.MixedWick
public import HTProof.Fields.LoopSquare

/-!
# The field part of the polarized identity with odd coefficients

Layer D, statement D1. Keep the relative signs of all marked
blocks when the fields alone need not have parity d. The resulting
identity holds over the polynomial ring in the loop parameter.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul TensorProduct Polynomial LoopPolynomial
open scoped Classical

variable {l n H T : ℕ} {A R ι : Type} [Ring A] [Algebra ℂ A] {D : Derivatives H A}
  (w : Fin l → Fin (n+1)) (s : Finset (Fin l)) (t : Fin (n+1) → ℕ)
  (η : Edge l → ℂ) (L : Letters D l) (P : Jets (Fin l) H)

theorem mixedWick_eq (hd : 0 < H+T) (hw : TotalParity (count s w) t (H+T))
    (hp : PairParity s η (H+T)) (hbar : A) :
    ∑ B, coefficientSign s t B w (H+T) • wickBlock w s η L P T hbar B =
      nestedSum L (fun p : Matching w => algebraMap ℂ A (wickFactor s η p)) P T hbar := by
  rw [nestedSum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [wickBlock,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  · rename_i ha
    dsimp only [pairValue]
    rw [← mul_smul_comm,← mul_smul_comm,smul_smul,mixedFactor s t B η a b hd hw hp ha.2.1,
      direct_eq_compose,mul_smul,← Algebra.smul_def]
  · rw [smul_zero]

namespace Operator.PairingData

variable (G : PairingData ι H T) (a : Fin l → ι) (hd : 0 < H+T)
  (u : Fin l → MvPolynomial (Fin H) ℂ)

theorem mixedInsertion_zero (c : ℂ) (hG : G.fields.Compatible) (hm : Monotone w)
    (hw : TotalParity (count (oddPlaces G.odd a) w) t (H+T)) :
    ∑ B, coefficientSign (oddPlaces G.odd a) t B w (H+T) • G.blockValue w a P c B hd = 0 := by
  have hz := nestedSum_zero (G.fields.letters a)
    (fun p : Matching w => algebraMap ℂ _ (wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p))
    P hd (algebraMap ℂ _ c) (fun i => derivative_scalar _ i c)
    (fun _ i => derivative_scalar _ i _)
  rw [← mixedWick_eq w _ t _ _ _ hd hw (G.fields.pair_parity a)] at hz
  rw [← Submodule.mkQ_apply] at hz
  have he := congrArg (project G.odd H) hz
  rw [map_zero] at he
  simp only [G.blockValue_eq a P c hG hm hd,← project_mk]
  refine Eq.trans ?_ he
  simp only [map_sum,map_smul]

variable [Ring R] [Algebra ℂ R] (h : R)

def mixedSquare : In G.odd H ⊗[ℂ] R :=
  ∑ B : Finset (Fin (n+1)),
    if hb : B.Nonempty then
      coefficientSign (oddPlaces G.odd a) t B w (H+T) •
        G.loopBlock w a h hd (Nat.sub_add_cancel (Finset.card_pos.mpr hb)).symm
          (tensorJets (u ∘ sectionLabel w B)) (tensorJets (u ∘ sectionLabel w Bᶜ))
    else 0

theorem mixedSquare_polynomial (hG : G.fields.Compatible) (hm : Monotone w)
    (hw : TotalParity (count (oddPlaces G.odd a) w) t (H+T)) :
    G.mixedSquare w t a hd u (X : ℂ[X]) = 0 := by
  apply values_injective
  funext c
  rw [mixedSquare,map_sum,Finset.sum_apply,map_zero,Pi.zero_apply,
    ← G.mixedInsertion_zero w t (tensorJets u) a hd c hG hm hw]
  refine Finset.sum_congr rfl fun B _ => ?_
  split
  · rw [map_smul,Pi.smul_apply,loopBlock_eval,iterateBlock_eq _ _ _ _ _ _ _ _ hm,
      together_tensorJets]
  · rename_i hb
    have hz : G.blockValue w a (tensorJets u) c B hd = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      apply ite_eq_right
      rintro ⟨_,i,_,hi⟩
      exact hb ⟨_,hi⟩
    rw [hz,smul_zero,map_zero,Pi.zero_apply]

theorem mixedSquare_zero (hG : G.fields.Compatible) (hm : Monotone w)
    (hw : TotalParity (count (oddPlaces G.odd a) w) t (H+T)) :
    G.mixedSquare w t a hd u h = 0 := by
  have he := congrArg ((aeval h).toLinearMap.lTensor (In G.odd H))
    (G.mixedSquare_polynomial w t a hd u hG hm hw)
  rw [map_zero,mixedSquare,map_sum] at he
  refine Eq.trans ?_ he
  rw [mixedSquare]
  refine Finset.sum_congr rfl fun B _ => ?_
  split
  · rw [map_smul,loopBlock_map,aeval_X]
  · rw [map_zero]

end Operator.PairingData
end HTProof.Pairing
end
