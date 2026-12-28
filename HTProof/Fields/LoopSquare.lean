module

public import HTProof.Fields.LoopBracket

/-!
# The polarized square over a complex algebra

Layer D, statement D1. Insert the output words over R and multiply
the two loop weights in R. A polynomial identity proves vanishing
for arbitrary loop parameter, including nilpotents. Field words
still have parity d before introducing any coupling coefficients.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph Koszul TensorProduct Polynomial LoopPolynomial
open scoped Classical

variable {ι R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
  {n k l H T : ℕ} (G : PairingData ι H T) (w : Fin l → Fin (n+1))
  (a : Fin l → ι) (h : R) (hd : 0 < H+T)
  {B : Finset (Fin (n+1))} (hB : B.card = k+1)
  (P : Jets (Fin (sectionSet w B).card) H) (Q : Jets (Fin (sectionSet w Bᶜ).card) H)

def loopBlock : In G.odd H ⊗[ℂ] R :=
  ∑ q : Matching (sectionOwner w hB),
    thetaSign (oddPlaces G.odd a) w B •
      LoopPolynomial.carry (G.loopBracket h (Tuple.monotone_sort (nextOwner q)) hd)
        ((slot q G.odd a Q).rTensor R (G.loopOutput (a ∘ sectionLabel w B) q P h))

theorem loopBlock_map (φ : R →ₐ[ℂ] S) :
    φ.toLinearMap.lTensor _ (G.loopBlock w a h hd hB P Q) =
      G.loopBlock w a (φ h) hd hB P Q := by
  rw [loopBlock,loopBlock,map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul,loopOutput,loopOutput,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
    LoopPolynomial.carry_tmul,LoopPolynomial.carry_tmul,times_map,loopBracket_map,map_pow]

theorem loopBlock_eval (c : ℂ) :
    values _ (G.loopBlock w a (X : ℂ[X]) hd hB P Q) c = G.iterateBlock w a c hd hB P Q := by
  rw [loopBlock,iterateBlock,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul,Pi.smul_apply,loopOutput,LinearMap.rTensor_tmul,LoopPolynomial.carry_tmul,values_times,
    loopBracket_eval,eval_pow,eval_X,output_scale _ _ _ _ c,map_smul,map_smul]

variable (u : Fin l → MvPolynomial (Fin H) ℂ)

def loopSquare : In G.odd H ⊗[ℂ] R :=
  ∑ C : Finset (Fin (n+1)),
    if hc : C.Nonempty then
      G.loopBlock w a h hd (Nat.sub_add_cancel (Finset.card_pos.mpr hc)).symm
        (tensorJets (u ∘ sectionLabel w C)) (tensorJets (u ∘ sectionLabel w Cᶜ))
    else 0

theorem loopSquare_map (φ : R →ₐ[ℂ] S) :
    φ.toLinearMap.lTensor _ (G.loopSquare w a h hd u) = G.loopSquare w a (φ h) hd u := by
  rw [loopSquare,loopSquare,map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  split
  · rw [loopBlock_map]
  · rw [map_zero]

theorem loopSquare_eval (c : ℂ) :
    values _ (G.loopSquare w a (X : ℂ[X]) hd u) c = G.iteratedSquare w u a c hd := by
  rw [loopSquare,iteratedSquare,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun C _ => ?_
  split
  · rw [loopBlock_eval]
  · simp

theorem loopSquare_polynomial (hG : G.fields.Compatible) (hm : Monotone w)
    (hw : Parity (oddPlaces G.odd a) w (H+T)) :
    G.loopSquare w a (X : ℂ[X]) hd u = 0 := by
  apply values_injective
  funext c
  rw [loopSquare_eval,iteratedSquare_zero _ _ _ _ _ _ hG hm hw,map_zero]
  rfl

theorem loopSquare_zero (hG : G.fields.Compatible) (hm : Monotone w)
    (hw : Parity (oddPlaces G.odd a) w (H+T)) :
    G.loopSquare w a h hd u = 0 := by
  have he := G.loopSquare_map w a (X : ℂ[X]) hd u (aeval h)
  rw [aeval_X,loopSquare_polynomial _ _ _ _ _ hG hm hw,map_zero] at he
  exact he.symm

end HTProof.Pairing.Operator.PairingData
end
