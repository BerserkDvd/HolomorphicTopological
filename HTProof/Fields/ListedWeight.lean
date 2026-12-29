module

public import HTProof.Fields.IntrinsicWeightEta
public import HTProof.Fields.JointWord
public import HTProof.Fields.WordFamilySums

/-!
# The contribution of a graph with vertices in the bulk and on a defect

Layer F, for statements D12 and D21 of `SPEC.md`. In the vector field on the coupling of a defect a
tuple of words and a matching of their letters give an interaction (`weightTerm`). It depends on the
words only through the list of their letters with derivatives and through the product of the
coefficients (`listedWeight`). The contribution of a tuple of words is the sum over the matchings
with the integrals as weights (`Finite.etaTuple_weight`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator Operator.JetWord TensorProduct Koszul Graph
open Graph.Defect.Intrinsic (wholeSign)
open scoped Classical

section Listed

variable {ι κ R : Type} {h t r s n l : ℕ} [Ring R] [Algebra ℂ R]

/-- **The contribution of a matching for listed letters** `a i` with the derivatives `z i` at the
vertices `w i`, with the coefficient `b` and any sign `χ` of the graphs. The vertices in `D` are on
the defect. -/
def listedWeight (D : Finset (Fin (n+1))) (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (χ : Orientation) (ℏ b : R) {w : Fin l → Fin (n+1)} (a : Fin l → ι ⊕ κ)
    (z : Fin l → MvPolynomial (Fin (h+r)) ℂ) (p : Matching w) : Local G.odd A r ⊗[ℂ] R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D (graph p) (colors D w a p) h t r s then
    (χ D (graph p) (colors D w a p) * wholeSign D h t r s *
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p) •
      (letterOperator A (a ∘ freeLabel p) hp.2.1 G.odd
        (contraction D (freeOwner p) (graph p) t s
          (differences _ _ _ (arrange p (tensorJets z)))) ⊗ₜ[ℂ] (ℏ ^ loops (n+1) p.val.card * b))
  else 0

variable {D : Finset (Fin (n+1))} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {χ : Orientation} {ℏ : R} {w : Fin l → Fin (n+1)} {a : Fin l → ι ⊕ κ}
  {z : Fin l → MvPolynomial (Fin (h+r)) ℂ} {p : Matching w}

/-- For the coefficient zero there is no contribution. -/
theorem listedWeight_zero : listedWeight D G A χ ℏ 0 a z p = 0 := by
  unfold listedWeight
  split_ifs
  · rw [mul_zero, tmul_zero, smul_zero]
  · rfl

/-- If the graph is not admissible, there is no contribution. Here `C` is the set of the edges with
the propagator of the fields on the defect. -/
theorem listedWeight_else {b : R} {C : Finset (Fin p.val.card)} (hC : colors D w a p = C)
    (hp : ¬((graph p).Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D (graph p) C h t r s)) :
    listedWeight D G A χ ℏ b a z p = 0 := by
  subst hC
  exact dite_eq_right hp

end Listed

namespace Finite

variable {ι κ R : Type} {h t r s n : ℕ} [Ring R] [Algebra ℂ R]
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- The contribution of a tuple of words with the integrals as weights. -/
theorem etaTuple_weight (ℏ : R) (b : Family ι (h+r) R) (y : Family (Label ι κ r) h R)
    (χ : Orientation) (hc : 0 < r+s) (e : Fin (n+1) → b.Index ⊕ y.Index) :
    etaTuple (G := G) (A := A) ℏ b y χ hc e = ∑ p, weightTerm (marked e) G A χ ℏ
      ((jointFamily b y).word ∘ e) ((jointFamily b y).parity ∘ e) ((jointFamily b y).coeff ∘ e)
        p := by
  unfold etaTuple
  split
  · exact Finset.sum_congr rfl fun p _ => etaTerm_eq_weight ..
  · rename_i hd
    exact (Finset.sum_eq_zero fun p _ => dite_eq_right fun hh => hd ⟨hh.2.2.1, hh.2.2.2.1⟩).symm

end Finite
end HTProof.Pairing.Defect.Intrinsic
end
