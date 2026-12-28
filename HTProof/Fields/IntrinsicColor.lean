module

public import HTProof.Fields.IntrinsicLift
public import HTProof.Universal.IntrinsicDiagram

/-!
# Two propagator degrees in one Wick matching

Section 7, F1. The independent pairings have no cross term. An
intrinsic propagator requires two confined endpoints. A bulk pairing
between two confined endpoints is retained until the form vanishes.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct Koszul
open scoped Classical
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (D : Finset (Fin (n+1))) (w : Fin k → Fin (n+1)) (a : Fin k → ι ⊕ κ)

def intrinsicEdge (e : Edge k) : Prop :=
  internal w D e ∧ (a (ofLex e).1).isRight ∧ (a (ofLex e).2).isRight

def colors (p : Matching w) : Finset (Fin p.val.card) :=
  Finset.univ.filter fun i => intrinsicEdge D w a (label p i)

theorem allowed (p : Matching w) : colors D w a p ⊆ (graph p).edgeSet D := by
  intro i hi
  exact (label_internal D p i).mp (Finset.mem_filter.mp hi).2.1

def pair (e : Edge k) : ℂ :=
  if (ofLex e).1 = (ofLex e).2 then 0 else
  match a (ofLex e).1, a (ofLex e).2 with
  | .inl i, .inl j => G.pair i j
  | .inr i, .inr j => if internal w D e then A.pair i j else 0
  | _, _ => 0

theorem pair_parity (e : Edge k) (hne : pair G A D w a e ≠ 0) :
    (-1 : ℂ)^((oddPlaces (Sum.elim G.odd A.odd) a ∩ ends e).card) =
      (-1 : ℂ)^((if intrinsicEdge D w a e then h+t else h+r+(t+s))-1) := by
  unfold pair at hne
  split at hne
  · contradiction
  rename_i hd
  let o := Sum.elim G.odd A.odd
  have hc : (oddPlaces o a ∩ ends e).card =
      (o (a (ofLex e).1)).toNat + (o (a (ofLex e).2)).toNat := by
    rw [Finset.inter_comm, ends, Finset.inter_insert, Finset.singleton_inter]
    cases hi : o (a (ofLex e).1) <;> cases hj : o (a (ofLex e).2) <;>
      simp [oddPlaces,hi,hj,hd]
  rw [hc,intrinsicEdge]
  cases hi : a (ofLex e).1 <;> cases hj : a (ofLex e).2 <;>
    simp [hi,hj,o] at hne ⊢
  · exact G.parity _ _ hne
  · by_cases hp : internal w D e
    · rw [ite_eq_left hp]
      exact A.parity _ _ (by simpa [hp] using hne)
    · simp [hp] at hne

theorem edge_parity (p : Matching w)
    (hn : wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p ≠ 0)
    (i : Fin p.val.card) :
    (-1 : ℂ)^((oddPlaces (Sum.elim G.odd A.odd) a ∩ ends (label p i)).card) =
      (-1 : ℂ)^((if i ∈ colors D w a p then h+t else h+r+(t+s))-1) := by
  simp only [colors,Finset.mem_filter,Finset.mem_univ,true_and]
  exact pair_parity G A D w a _ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn)
    (label p i) (label_mem p i))

end HTProof.Pairing.Defect.Intrinsic
end
