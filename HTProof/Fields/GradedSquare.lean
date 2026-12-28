module

public import HTProof.Fields.GradedCoupling
public import HTProof.Fields.MixedSquare

/-!
# The polarized identity with homogeneous parameters

Layer D, statement D1. Apply the bracket to the selected words.
Place θ to the left of the result in the final slot of the second
bracket. Its coefficient is carried by the inserted tensor, so the
extra scalar at that slot is 1. The signs use the parity of the
combined words, allowing either parity for an individual field.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph Koszul TensorProduct LoopPolynomial
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {n k l H T : ℕ}
  (G : PairingData ι H T) (w : Fin l → Fin (n+1)) (a : Fin l → ι)
  (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h : R) (hd : 0 < H+T)
  {B : Finset (Fin (n+1))} (hB : B.card = k+1)
  (P : Jets (Fin (sectionSet w B).card) H) (Q : Jets (Fin (sectionSet w Bᶜ).card) H)

def gradedBlock : In G.odd H ⊗[ℂ] R :=
  let f := count (oddPlaces G.odd a) w
  let i := B.orderEmbOfFin hB
  let j := Bᶜ.orderEmbOfFin rfl
  ∑ q : Matching (sectionOwner w hB),
    (-1 : ℂ)^((H+T)*Bᶜ.card) •
      LoopPolynomial.carry
        (G.gradedBracket (finalWord (f ∘ j) (H+T+1 + ∑ v ∈ B, t v))
          (finalWord (t ∘ j) 0) (finalWord (r ∘ j) 1)
          h (Tuple.monotone_sort (nextOwner q)) hd)
        ((slot q G.odd a Q).rTensor R
          (G.gradedOutput (f ∘ i) (t ∘ i) (r ∘ i) (a ∘ sectionLabel w B) h q P))

theorem gradedBlock_eq (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hr : SuperCommutes t r) (hh : ∀ x, Commute h x) :
    G.gradedBlock w a t r h hd hB P Q =
      times (collect (count (oddPlaces G.odd a) w) t r Finset.univ)
        (coefficientSign (oddPlaces G.odd a) t B w (H+T) • G.loopBlock w a h hd hB P Q) := by
  rw [gradedBlock,loopBlock,Finset.smul_sum,map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [gradedBracket,gradedOutput,collect_mark,collect_restrict,loopOutput,
    times_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
    carry_order _ _ _ _ _ ((hh _).pow_left _),smul_mul_assoc,times_smul,smul_smul]
  have hθ : thetaSign (oddPlaces G.odd a) w B * thetaSign (oddPlaces G.odd a) w B = 1 :=
    negOne_sq _
  conv_rhs =>
    rw [map_smul,← times_smul,collect_marked _ _ _ _ _ hp hr,times_smul,map_smul,
      smul_smul,mul_comm _ (thetaSign _ _ _),← mul_assoc,hθ,one_mul]
  rfl

variable (u : Fin l → MvPolynomial (Fin H) ℂ)

def gradedSquare : In G.odd H ⊗[ℂ] R :=
  ∑ B : Finset (Fin (n+1)),
    if hb : B.Nonempty then
      G.gradedBlock w a t r h hd (Nat.sub_add_cancel (Finset.card_pos.mpr hb)).symm
        (tensorJets (u ∘ sectionLabel w B)) (tensorJets (u ∘ sectionLabel w Bᶜ))
    else 0

theorem gradedSquare_eq (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hr : SuperCommutes t r) (hh : ∀ x, Commute h x) :
    G.gradedSquare w a t r h hd u =
      times (collect (count (oddPlaces G.odd a) w) t r Finset.univ)
        (G.mixedSquare w t a hd u h) := by
  rw [gradedSquare,mixedSquare,map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  split
  · rw [gradedBlock_eq _ _ _ _ _ _ _ _ _ _ hp hr hh]
  · rw [map_zero]

theorem gradedSquare_zero (hG : G.fields.Compatible) (hm : Monotone w)
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hr : SuperCommutes t r) (hh : ∀ x, Commute h x) :
    G.gradedSquare w a t r h hd u = 0 := by
  rw [gradedSquare_eq _ _ _ _ _ _ _ _ hp hr hh,mixedSquare_zero _ _ _ _ _ _ _ hG hm hp,map_zero]

end HTProof.Pairing.Operator.PairingData
end
