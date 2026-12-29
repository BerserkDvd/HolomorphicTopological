module

public import HTProof.Fields.ClassicalBracket
public import HTProof.Fields.IteratedBracket

/-!
# The contribution of a matching of listed letters

Layer F. A bracket of words is a sum over the matchings of their letters. The contribution of a
matching depends on the words only through the list of their letters with derivatives and through
the product of the coefficients (`Operator.PairingData.matchingTerm`). It contains the product of
the pairings of the paired letters (`Operator.PairingData.matchingTerm_eq`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul TensorProduct
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T n l : ℕ} (G : PairingData ι H T)

/-- **The contribution of a matching** of the letters `a i` with the derivatives `z i` at the
vertices `w i`: the signs, the pairings and the interaction given by the remaining letters, with the
loop parameter `h` and the coefficient `b`. -/
def matchingTerm {w : Fin l → Fin (n+1)} (a : Fin l → ι) (z : Fin l → MvPolynomial (Fin H) ℂ)
    (h b : R) (p : Matching w) : In G.odd H ⊗[ℂ] R :=
  ((diagonal (H+T) (n+1) * wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p) •
    G.realizeClass (a ∘ freeLabel p) (jetClass _ _ (wickJet p T (tensorJets z)))) ⊗ₜ[ℂ]
      (h ^ loops (n+1) p.val.card * b)

/-- The contribution of a matching with the pairings written as a separate factor. -/
theorem matchingTerm_eq {w : Fin l → Fin (n+1)} (a : Fin l → ι)
    (z : Fin l → MvPolynomial (Fin H) ℂ) (h b : R) (p : Matching w) : G.matchingTerm a z h b p =
      (∏ e ∈ p.val, G.pair (a (ofLex e).1) (a (ofLex e).2)) •
        G.realizeClass (a ∘ freeLabel p) (jetClass _ _ (wickJet p T (tensorJets z))) ⊗ₜ[ℂ]
          ((diagonal (H+T) (n+1) * signs (oddPlaces G.odd a) (grouped w) (grouped (rankOf p))) •
            (h ^ loops (n+1) p.val.card * b)) := by
  have h1 : ∏ e ∈ p.val, G.fields.coeff a e =
      ∏ e ∈ p.val, G.pair (a (ofLex e).1) (a (ofLex e).2) :=
    Finset.prod_congr rfl fun e he => ite_eq_right (p.prop.ordered e he).ne
  rw [matchingTerm, wickFactor, h1, ← smul_tmul', tmul_smul, smul_smul]
  refine congrArg (· • _) ?_
  ring

end HTProof.Pairing.Operator.PairingData
end
