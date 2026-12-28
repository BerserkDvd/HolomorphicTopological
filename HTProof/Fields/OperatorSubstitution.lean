module

public import HTProof.Fields.OperatorVacuum
public import HTProof.Fields.Regroup
public import HTProof.Fields.SurvivorComposition

/-!
# The outer bracket of interactions in the polarized identity

Layer D, statement D1. Apply the bracket on the graded symmetric
quotient to the polynomial left by the inner contraction. The
marked vertex is last. A constant at that vertex can be discarded.
The output is taken modulo constants and total derivatives.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul
open scoped Classical

variable {n l H T : ℕ} {w : Fin l → Fin (n+1)} (B : Finset (Fin (n+1))) (x : Inside w B)
  {A ι : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}

theorem nextBracket_vacuum (s : Finset (Fin l)) (η : Edge l → ℂ)
    (L : Letters d l) (P : Jets (Fin l) H) (hbar : A)
    (ha : allowedFirst B x H T) (hv : ¬ ∃ i ∈ unused x.val, w i ∈ B) :
    nextBracket s η B x L P T hbar = 0 := by
  rw [nextBracket,wickBracket,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun y _ => wickTerm_off _ _ _ _ _ _ ?_
  exact fun h => hv (inner_survivor B x _ ((accepts_expand_iff B x y).mpr ⟨ha,h⟩))

namespace Fields

variable (F : Fields d T ι) (a : Fin l → ι)

theorem free_odd (p : Matching w) :
    oddPlaces F.odd (a ∘ freeLabel p) = freeOdd p (oddPlaces F.odd a) := by
  ext
  simp [oddPlaces,freeOdd]

theorem free_pair (p : Matching w) :
    F.coeff (a ∘ freeLabel p) = freePair (F.coeff a) p := by
  funext e
  change F.coeff _ e = F.coeff a (toLex (freeLabel p (ofLex e).1,freeLabel p (ofLex e).2))
  simp [coeff]

end Fields

namespace Operator.PairingData

variable (G : PairingData ι H T) (a : Fin l → ι) (P : Jets (Fin l) H) (c : ℂ)

/-- Form the input class from the first contraction on the block.
All jets of the other inputs are present as spectator variables. -/
def nextInput :
    Inputs G.odd ((collapse B ∘ freeOwner x.val) ∘ Tuple.sort (collapse B ∘ freeOwner x.val)) H :=
  G.groupedInput (a ∘ freeLabel x.val) (collapse B ∘ freeOwner x.val) (firstJet B x T P)

theorem bracket_next (hG : G.fields.Compatible) (hd : 0 < H+T) :
    G.bracket (algebraMap ℂ _ c) (fun i => derivative_scalar G.odd i c)
      (Tuple.monotone_sort (collapse B ∘ freeOwner x.val)) hd (G.nextInput B x a P) =
    (totalsOp G.odd H).mkQ (remove G.odd H
      (nextBracket (oddPlaces G.odd a) (G.fields.coeff a) B x (G.fields.letters a) P T
        (algebraMap ℂ _ c))) := by
  rw [nextInput, bracket_regroup _ _ _ _ hG, G.fields.free_pair]
  have he : oddPlaces G.odd (a ∘ freeLabel x.val) = freeOdd x.val (oddPlaces G.odd a) :=
    G.fields.free_odd a _
  rw [he]
  rfl

variable (w) in
def blockValue (B : Finset (Fin (n+1))) (hd : 0 < H+T) : In G.odd H :=
  ∑ x : Inside w B,
    if allowedFirst B x H T ∧ (∃ i ∈ unused x.val, w i ∈ B) then
      (c ^ loops B.card x.val.val.card) •
        ((thetaSign (oddPlaces G.odd a) w B *
          firstFactor (oddPlaces G.odd a) (G.fields.coeff a) B x (H+T)) •
          G.bracket (algebraMap ℂ _ c) (fun i => derivative_scalar G.odd i c)
            (Tuple.monotone_sort (collapse B ∘ freeOwner x.val)) hd (G.nextInput B x a P))
    else 0

variable (w) in
def insertionSum (hd : 0 < H+T) : In G.odd H :=
  ∑ C : Finset (Fin (n+1)), G.blockValue w a P c C hd

theorem blockValue_eq (hG : G.fields.Compatible) (hw : Monotone w) (hd : 0 < H+T)
    (C : Finset (Fin (n+1))) :
    G.blockValue w a P c C hd =
      (totalsOp G.odd H).mkQ (remove G.odd H (wickBlock w (oddPlaces G.odd a)
        (G.fields.coeff a) (G.fields.letters a) P T (algebraMap ℂ _ c) C)) := by
  rw [← substitutedBlock_eq _ _ _ _ hw]
  unfold blockValue substitutedBlock
  simp only [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases ha : allowedFirst C u H T
  · rw [ite_eq_left ha, ← map_pow, ← Algebra.smul_def, map_smul, map_smul,
      map_smul, map_smul]
    by_cases hv : ∃ i ∈ unused u.val, w i ∈ C
    · rw [ite_eq_left ⟨ha,hv⟩, bracket_next _ _ _ _ _ _ hG]
    · rw [ite_eq_right (fun h => hv h.2),nextBracket_vacuum _ _ _ _ _ _ _ ha hv,
        map_zero,map_zero,smul_zero,smul_zero]
  · simp [ha]

theorem insertionSum_eq (hG : G.fields.Compatible) (hw : Monotone w) (hd : 0 < H+T) :
    G.insertionSum w a P c hd = (totalsOp G.odd H).mkQ (G.positiveSquare w a P c) := by
  rw [positiveSquare_eq,insertionSum,wickSum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun C _ => G.blockValue_eq a P c hG hw hd C

theorem insertionSum_zero (hG : G.fields.Compatible) (hm : Monotone w) (hd : 0 < H+T)
    (hw : Parity (oddPlaces G.odd a) w (H+T)) :
    G.insertionSum w a P c hd = 0 := by
  rw [insertionSum_eq _ _ _ _ hG hm]
  exact G.positiveSquare_zero w a P c hd hw

end Operator.PairingData

end HTProof.Pairing
end
