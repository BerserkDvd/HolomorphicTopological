module

public import HTProof.Fields.EtaDiagonal

/-!
# The defect through quadratic order

Layer D, for D3. A two-vertex graph has no proper Laman
subgraph with an edge. When the cube of the parameter ideal
vanishes, the effective defect therefore agrees with the
integrated eta interaction at every positive scale.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Pairing IntegralSum

variable {n m k H T : ℕ}

theorem Graph.no_proper_pair (G : Graph 2 (m+1)) :
    G.properLamanSets H T = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro C hC
  obtain ⟨hn,he,_⟩ := G.mem_properLamanSets.mp hC
  exact hn (Finset.eq_univ_of_card C (by
    have h₁ := G.card_ge_two he
    have h₂ := Finset.card_le_univ C
    rw [Fintype.card_fin] at h₂ ⊢
    omega))

namespace Pairing.TestField

open MvPolynomial

variable {ι J σ R : Type} [LinearOrder σ] [Fintype J] [Fintype σ] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} (φ : TestField odd H T σ J) (a : Fin k → ι) (ρ : Fin k → Fin 2)
  (G : Graph 2 m) (r : R) (hk : 0 < k) (hg : G.Connected)

theorem edgeWord_two (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H)) (L : ℝ) :
    value (TestIntegral.insertion L) (φ.edgeWord a ρ r G hg hk q l) =
      value TestIntegral.diagonal (φ.edgeWord a ρ r G hg hk q l) := by
  cases m with
  | zero => simp [edgeWord]
  | succ m =>
    simp only [edgeWord,map_sum,value_single,TestIntegral.insertion,TestIntegral.diagonal,
      Graph.no_proper_pair,Finset.sum_empty,add_zero]

theorem edgePolynomial_two (P : EdgeJets m (Fin k) H) (L : ℝ) :
    value (TestIntegral.insertion L) (φ.edgePolynomial a ρ G r hk hg P) =
      value TestIntegral.diagonal (φ.edgePolynomial a ρ G r hk hg P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial p c => rw [edgePolynomial_monomial,map_smul,map_smul,edgeWord_two]

end Pairing.TestField

namespace Pairing.Operator.PairingData

open JetWord
open scoped Classical

variable {ι R σ J β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ]
  [Fintype J] [Fintype β] (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (L : ℝ)

theorem connectedTerm_two (x : Fin 2 → JetWord ι H) (t : Fin 2 → ℕ) (r : Fin 2 → R)
    (p : Matching (JetWord.owner x)) :
    value (TestIntegral.insertion L) (G.connectedTerm φ h x t r p) =
      value TestIntegral.diagonal (G.connectedTerm φ h x t r p) := by
  unfold connectedTerm
  split
  · rw [map_smul,map_smul,TestField.edgePolynomial_two]
  · rw [map_zero,map_zero]

theorem effectiveDefect_two :
    G.effectiveDefect φ h X v c 3 L = G.diagonalDefect φ h X v c 3 := by
  simp only [effectiveDefect,diagonalDefect,expansion,map_add,connectedExpansion,
    show 3-2 = 1 from rfl,Finset.sum_range_one,connectedOrder,map_sum,map_smul,
    G.connectedTerm_two φ h L]
  congr 1
  simp [TestField.vertexTerm,TestField.vertexWord,map_sum,value_single,
    TestIntegral.insertion,TestIntegral.diagonal]

theorem effectiveDefect_cube (hd : 0 < H+T) {I : Ideal R} {b : ℕ}
    (hb : I^b = ⊥) (hc : ∀ i, c i ∈ I) (h3 : I^3 = ⊥) :
    G.effectiveDefect φ h X v c b L =
      G.interaction φ (G.etaWord X b) (G.etaCoeff h X v c b) := by
  rw [← G.diagonalDefect_eq_eta φ h X v c b hd]
  unfold effectiveDefect diagonalDefect
  rw [G.expansion_independent φ h X v c hb h3 hc]
  exact G.effectiveDefect_two φ h X v c L

end Pairing.Operator.PairingData
end HTProof
end
