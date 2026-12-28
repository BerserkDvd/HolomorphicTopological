module

public import HTProof.Fields.EtaOutput
public import HTProof.Fields.VariationCutoff

/-!
# Substituting the output of eta into eta

Layer D, statement D1. The direction is the explicit expansion of
the first bracket sum. Use the odd extension at outer cutoff m.
If I^b = 0 the right coefficient is independent of m for m ≥ b-1.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord Koszul TensorProduct OddExtension
open scoped Classical

variable {ι R β : Type} [Ring R] [Algebra ℂ R] [Fintype β] {H T : ℕ}
  (G : PairingData ι H T) (hd : 0 < H+T) (h : R) (τ : R →ₐ[ℂ] R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (b : ℕ)

theorem present_eta_shift :
    G.present (Sum.elim X (G.etaWord X b))
      (G.shiftedCoeff τ X c (G.etaWord X b) (G.etaCoeff h X v c b)) =
    (includeBase τ).toLinearMap.lTensor _ (G.present X c) +
      G.thetaLeft τ (G.finiteEta hd h X v c b) := by
  rw [present_shift,G.present_eta hd]

def etaSquare (m : ℕ) : In G.odd H ⊗[ℂ] R :=
  (rightCoeff R).lTensor _ (G.finiteEta hd (includeBase τ h)
    (Sum.elim X (G.etaWord X b)) (shiftedDegree v (G.etaDegree X v b))
    (G.shiftedCoeff τ X c (G.etaWord X b) (G.etaCoeff h X v c b)) m)

theorem etaSquare_eq (m : ℕ) :
    G.etaSquare hd h τ X v c b m = G.firstVariation hd h τ X v c
      (G.etaWord X b) (G.etaDegree X v b) (G.etaCoeff h X v c b) m :=
  G.finiteEta_shift hd h τ X v c _ _ _ m

variable {I : Ideal R} (hτ : ∀ z ∈ I, τ z ∈ I) (hc : ∀ i, c i ∈ I)

include hτ hc in
theorem etaSquare_cutoff (hb : I^b = ⊥) (m : ℕ) (hm : b ≤ m+1) :
    G.etaSquare hd h τ X v c b m = G.firstVariation hd h τ X v c
      (G.etaWord X b) (G.etaDegree X v b) (G.etaCoeff h X v c b) (b-1) :=
  G.finiteEta_shift_cutoff hd h τ X v c _ _ _ hb hτ hc (G.etaCoeff_mem h X v c b hc) m hm

include hτ hc in
theorem etaSquare_cube (h3 : I^3 = ⊥) (m : ℕ) :
    G.etaSquare hd h τ X v c b m = 0 :=
  G.finiteEta_shift_cube hd h τ X v c _ _ _ hτ hc (G.etaCoeff_mem h X v c b hc) h3 m

end HTProof.Pairing.Operator.PairingData
end
