module

public import HTProof.Analysis.TensorCoefficients
public import HTProof.Fields.ListedJets
public import HTProof.Fields.CoefficientFactors

/-!
# The term of a tuple of words

Layer F, for statement D21 of `SPEC.md`. The vector field of statement D12 is a sum over tuples of
words in the bulk and on the defect. The term of a tuple is the sum over all matchings of the
letters (`tupleTerm`).

* `tupleTerm_listed`: the letters can be listed in any order in which the letters of each word keep
  their order. Then the term is a sum over all sets of pairs of letters, where a set which is not a
  matching gives zero (`pairsJets`).
* `pairsJets_mul`: an even factor of the coefficients is a factor of the contribution of a set of
  pairs.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open TensorProduct
open scoped Classical

namespace Defect.Intrinsic

open Operator Koszul JetWord

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s n l : ℕ}

/-! ### The term of a tuple of words -/

/-- **The sum over the matchings of the letters of a tuple of words**, with all signs. The vertices
in `D` are on the defect. -/
def tupleTerm (D : Finset (Fin (n+1))) (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (ℏ : R) (X : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) :
    Local G.odd A r ⊗[ℂ] R := ∑ p, orderedTerm D G A ℏ X u c p

section Terms

variable {D : Finset (Fin (n+1))} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {ℏ : R}
  {X : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)} {u : Fin (n+1) → ℕ} {c : Fin (n+1) → R}

/-- The parities which are given for the coefficients that are zero do not matter. -/
theorem tupleTerm_parity {u' : Fin (n+1) → ℕ}
    (hu : ∀ i, c i = 0 ∨ (-1 : ℂ)^u i = (-1 : ℂ)^u' i) :
    tupleTerm D G A ℏ X u c = tupleTerm D G A ℏ X u' c := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [orderedTerm, orderedTerm, collect_congr (fun _ _ => rfl) fun i _ => hu i]

/-- If the product of the coefficients is zero, there is no contribution. -/
theorem tupleTerm_zero (h0 : ∀ f, collect f u c Finset.univ = 0) :
    tupleTerm D G A ℏ X u c = 0 := by
  refine Finset.sum_eq_zero fun q _ => ?_
  unfold orderedTerm
  dsimp only
  split_ifs with hp
  · rw [h0, mul_zero, tmul_zero, smul_zero]
  · rfl

end Terms

/-! ### The contribution of a set of pairs of letters -/

/-- **The contribution of a set of pairs of letters.** It is zero if the pairs are not a
matching. -/
def pairsJets (D : Finset (Fin (n+1))) (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (ℏ b : R) (a : Fin l → ι ⊕ κ) (z : Fin l → MvPolynomial (Fin (h+r)) ℂ) (w : Fin l → Fin (n+1))
    (S : Finset (Edge l)) : Local G.odd A r ⊗[ℂ] R :=
  if hS : Legal w S then listedJets D G A ℏ b a z ⟨S, hS⟩ else 0

section Pairs

variable {D : Finset (Fin (n+1))} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {ℏ : R} {a : Fin l → ι ⊕ κ} {z : Fin l → MvPolynomial (Fin (h+r)) ℂ} {w : Fin l → Fin (n+1)}
  {X : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)} {u : Fin (n+1) → ℕ} {c : Fin (n+1) → R}

/-- The sum over the matchings is the sum over all sets of pairs. -/
theorem sum_pairsJets (b : R) :
    ∑ S, pairsJets D G A ℏ b a z w S = ∑ p : Matching w, listedJets D G A ℏ b a z p := by
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun S hS => ?_)
    fun p => ?_
  · exact dite_eq_right fun h1 => hS ⟨⟨S, h1⟩, rfl⟩
  · rw [pairsJets, dite_eq_left p.prop]

/-- **The contribution is linear in the coefficient.** -/
theorem pairsJets_mul {x : R} (hx : ∀ s, Commute x s) (b : R) (S : Finset (Edge l)) :
    pairsJets D G A ℏ (x * b) a z w S =
      coeffMul (Local G.odd A r) x (pairsJets D G A ℏ b a z w S) := by
  unfold pairsJets
  split
  · unfold listedJets
    split
    · have h1 (y : R) : y * (x * b) = x * (y * b) := by
        rw [← mul_assoc, ← (hx y).eq, mul_assoc]
      rw [map_smul, coeffMul_tmul, h1]
    · exact (map_zero _).symm
  · exact (map_zero _).symm

/-- **The term of a tuple of words as a sum over the sets of pairs of its letters**, listed in any
order. -/
theorem tupleTerm_listed (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
    (hc : 0 < r+s) (hD : Fin.last n ∈ D) (hu : Dᶜ.Nonempty) (hr : ∀ i, Reads w a z i (X i)) :
    tupleTerm D G A ℏ X u c = ∑ S, pairsJets D G A ℏ
      (collect (degree (Sum.elim G.odd A.odd) ∘ X) u c Finset.univ) a z w S := by
  rw [sum_pairsJets]
  exact sum_orderedTerm_jets ℏ a z hD ⟨_, hD⟩ hu hc hG hA hd X u c hr

end Pairs

end Defect.Intrinsic

end HTProof.Pairing
end
