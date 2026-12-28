module

public import HTProof.Fields.FieldIntegrals
public import HTProof.Fields.MatchOutput

/-!
# The connected expansion on finite presentations

Layer D, statements D2 and D3. The isolated vertex is the linear
term. At every higher arity take the connected matchings with
external legs. Pack the pairs first, retain all surviving letters
in order and use the signed differences for the shifts. The
coefficient includes the loop power and the ordered product
of the parameters.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul TensorProduct JetWord Graph
open scoped Classical

variable {ι R σ J β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ]
  [Fintype J] {H T n : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J)
  (h : R) (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)

def connectedTerm (p : Matching (JetWord.owner x)) : Expansion H T σ R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    wickFactor (oddPlaces G.odd (labels x)) (G.fields.coeff (labels x)) p •
      φ.edgePolynomial (labels x ∘ freeLabel p) (freeOwner p) (graph p)
        (G.matchWeight x t r h p) hp.2 hp.1
        (differences _ _ _ (arrange p (tensorJets (jets x))))
  else 0

theorem connectedTerm_bare (p : Matching (JetWord.owner x)) :
    IntegralSum.value TestIntegral.bare (G.connectedTerm φ h x t r p) = 0 := by
  unfold connectedTerm
  split
  · rw [map_smul,TestField.edgePolynomial_bare,smul_zero]
  · exact map_zero _

theorem connectedTerm_cutoff {I : Ideal R} {b : ℕ} (hb : I^b = ⊥)
    (hc : ∀ i, r i ∈ I) (hn : b ≤ n+1) (p : Matching (JetWord.owner x)) :
    G.connectedTerm φ h x t r p = 0 := by
  unfold connectedTerm
  split
  · rw [matchWeight,collect_cutoff _ _ _ hb hc hn,mul_zero,
      TestField.edgePolynomial_zero,smul_zero]
  · rfl

variable [Fintype β] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)

def connectedOrder (k : ℕ) : Expansion H T σ R :=
  (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → β, ∑ p, G.connectedTerm φ h (X ∘ e) (v ∘ e) (c ∘ e) p

def connectedExpansion (b : ℕ) : Expansion H T σ R :=
  ∑ k ∈ Finset.range (b-2), G.connectedOrder φ h X v c k

def expansion (b : ℕ) : Expansion H T σ R :=
  (∑ i, φ.vertexTerm (c i) (X i)) + G.connectedExpansion φ h X v c b

theorem connectedOrder_cutoff {I : Ideal R} {b : ℕ} (hb : I^b = ⊥)
    (hc : ∀ i, c i ∈ I) (k : ℕ) (hk : b ≤ k+2) :
    G.connectedOrder φ h X v c k = 0 := by
  rw [connectedOrder,Finset.sum_eq_zero,smul_zero]
  exact fun e _ => Finset.sum_eq_zero fun p _ =>
    G.connectedTerm_cutoff φ h _ _ _ hb (fun i => hc (e i)) hk p

theorem expansion_stable {I : Ideal R} {b m : ℕ} (hb : I^b = ⊥)
    (hc : ∀ i, c i ∈ I) (hm : b ≤ m) :
    G.expansion φ h X v c b = G.expansion φ h X v c m := by
  unfold expansion connectedExpansion
  congr 1
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hm 2)) ?_
  intro k _ hn
  rw [Finset.mem_range] at hn
  exact G.connectedOrder_cutoff φ h X v c hb hc k (by omega)

theorem expansion_independent {I : Ideal R} {b m : ℕ} (hb : I^b = ⊥)
    (hm : I^m = ⊥) (hc : ∀ i, c i ∈ I) :
    G.expansion φ h X v c b = G.expansion φ h X v c m := by
  rcases le_total b m with h|h
  · exact G.expansion_stable φ _ X v c hb hc h
  · exact (G.expansion_stable φ _ X v c hm hc h).symm

theorem connected_bare (b : ℕ) :
    IntegralSum.value TestIntegral.bare (G.connectedExpansion φ h X v c b) = 0 := by
  simp only [connectedExpansion,connectedOrder,map_sum,map_smul,connectedTerm_bare,
    Finset.sum_const_zero,smul_zero]

end HTProof.Pairing.Operator.PairingData
end
