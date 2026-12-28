module

public import HTProof.Fields.EtaRectangle

/-!
# Eta squares to zero on finite homogeneous presentations

Layer D, statement D1. Start from a finite sum of jet words with
supercommuting homogeneous coefficients in a nilpotent ideal.
Compute eta, present each output by its surviving jet monomials,
add θ times that presentation and evaluate eta again. The right
coefficient of θ vanishes in `In ⊗ R`, as an interaction with coefficients.

This statement uses a presentation of the input. The passage to
classes uses the separate descent theorem in EtaDescent.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord Koszul TensorProduct OddExtension
open scoped Classical

variable {ι R β : Type} [Ring R] [Algebra ℂ R] [Fintype β] {H T : ℕ}
  (G : PairingData ι H T) (hd : 0 < H+T) (h : R) (τ : R →ₐ[ℂ] R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) {I : Ideal R} {b : ℕ}
  (hG : G.fields.Compatible) (hh : ∀ x, Commute h x) (he : τ h = h)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (ht : ∀ i, τ (c i) = (-1 : ℂ)^v i • c i)
  (hr : ∀ i j, c i * c j = interchange (v i) (v j) • (c j * c i))
  (hb : I^b = ⊥) (hc : ∀ i, c i ∈ I)

include hG hh he hp ht hr hb hc

/-- For the bound b on the parameter ideal use b+1 in the odd extension. -/
theorem etaSquare_zero : G.etaSquare hd h τ X v c b (b+1) = 0 := by
  rw [G.etaSquare_rectangle hd h τ X v c b hG hh hp ht hr,
    G.thetaFamily_zero hd h τ X v c hG hh he hp ht hr hb hc,map_zero]

/-- Any larger outer truncation works, as do b and b-1, since the
direction begins in the square of the parameter ideal. -/
theorem etaSquare_zero_of_le (hτ : ∀ x ∈ I, τ x ∈ I) (m : ℕ) (hm : b ≤ m+1) :
    G.etaSquare hd h τ X v c b m = 0 := by
  rw [G.etaSquare_cutoff hd h τ X v c b hτ hc hb m hm,
    ← G.etaSquare_cutoff hd h τ X v c b hτ hc hb (b+1) (by omega)]
  exact G.etaSquare_zero hd h τ X v c hG hh he hp ht hr hb hc

end HTProof.Pairing.Operator.PairingData
end
