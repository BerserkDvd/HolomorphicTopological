module

public import HTProof.Fields.GradedSquare
public import HTProof.Fields.ThetaOutput

/-!
# Inserting an odd parameter into the actual bracket

Layer D, statement D1. The last input of the second bracket is
z times the output of the first. No sign is imposed on this sum.
Move z to the right after the two operations. Its sign is independent
of the selected subset because d times the inner arity is even
whenever the inner graph is Laman.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph Koszul TensorProduct LoopPolynomial
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {n k l H T : ℕ}
  (G : PairingData ι H T) (w : Fin l → Fin (n+1)) (a : Fin l → ι)
  (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h z : R) (hd : 0 < H+T)
  {B : Finset (Fin (n+1))} (hB : B.card = k+1)
  (P : Jets (Fin (sectionSet w B).card) H) (Q : Jets (Fin (sectionSet w Bᶜ).card) H)

def thetaBlock : In G.odd H ⊗[ℂ] R :=
  let f := count (oddPlaces G.odd a) w
  let j := Bᶜ.orderEmbOfFin rfl
  ∑ q : Matching (sectionOwner w hB),
    LoopPolynomial.carry
      (G.gradedBracket (finalWord (f ∘ j) (H+T+1 + ∑ v ∈ B, t v))
        (finalWord (t ∘ j) 0) (finalWord (r ∘ j) 1)
        h (Tuple.monotone_sort (nextOwner q)) hd)
      ((slot q G.odd a Q).rTensor R (G.thetaOutput a t r h z q P))

def thetaRightSign (d m : ℕ) := (-1 : ℂ)^(d+1) * (-1 : ℂ)^(d*m)

theorem thetaBlock_eq (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hz : OddAgainst t r z) (hh : Commute h z) :
    G.thetaBlock w a t r h z hd hB P Q =
      thetaRightSign (H+T) (n+1) • times z (G.gradedBlock w a t r h hd hB P Q) := by
  rw [thetaBlock,gradedBlock,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [thetaOutput_eq _ _ _ _ _ _ _ _ hd hp hz hh,map_smul,map_times,map_smul,carry_right]
  by_cases hn : G.output (a ∘ sectionLabel w B) 1 q P = 0
  · simp [selectedOutput,gradedOutput,loopOutput,hn]
  have hl := (G.output_support _ q P hn).1
  have hc : B.card + Bᶜ.card = n+1 := by simp
  have he : thetaRightSign (H+T) (n+1) * (-1 : ℂ)^((H+T)*Bᶜ.card) =
      (-1 : ℂ)^(H+T+1) := by
    rw [thetaRightSign,← congrArg (fun x => (H+T)*x) hc,mul_add,
      pow_add (-1 : ℂ) ((H+T)*B.card),hB,laman_even _ hd hl,one_mul,
      mul_assoc,negOne_sq,mul_one]
  conv_rhs => rw [map_smul,smul_smul,he]
  rfl

variable (u : Fin l → MvPolynomial (Fin H) ℂ)

def thetaSquare : In G.odd H ⊗[ℂ] R :=
  ∑ B : Finset (Fin (n+1)),
    if hb : B.Nonempty then
      G.thetaBlock w a t r h z hd (Nat.sub_add_cancel (Finset.card_pos.mpr hb)).symm
        (tensorJets (u ∘ sectionLabel w B)) (tensorJets (u ∘ sectionLabel w Bᶜ))
    else 0

theorem thetaSquare_eq (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hz : OddAgainst t r z) (hh : Commute h z) :
    G.thetaSquare w a t r h z hd u =
      thetaRightSign (H+T) (n+1) • times z (G.gradedSquare w a t r h hd u) := by
  rw [thetaSquare,gradedSquare,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  split
  · rw [thetaBlock_eq _ _ _ _ _ _ _ _ _ _ _ hp hz hh]
  · rw [map_zero,smul_zero]

theorem thetaSquare_zero (hG : G.fields.Compatible) (hm : Monotone w)
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hr : SuperCommutes t r) (hh : ∀ x, Commute h x) (hz : OddAgainst t r z) :
    G.thetaSquare w a t r h z hd u = 0 := by
  rw [thetaSquare_eq _ _ _ _ _ _ _ _ _ hp hz (hh z),
    gradedSquare_zero _ _ _ _ _ _ _ _ hG hm hp hr hh,map_zero,smul_zero]

end HTProof.Pairing.Operator.PairingData
end
