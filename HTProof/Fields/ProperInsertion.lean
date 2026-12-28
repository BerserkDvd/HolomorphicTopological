module

public import HTProof.Fields.InsertionAction

/-!
# The positive-scale insertion on an arbitrary derivative word

Layer F, for D3. At each proper Laman collision, evaluate the
exterior amplitude on the inner contraction. Its graph need not
be Laman. The whole test form may carry correlated coefficients.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph
open scoped Classical

variable {k n m H T : ℕ} (G : Graph (n+1) (m+1)) (C : Finset (Fin (n+1)))
  (ρ : Fin k → Fin (n+1)) {a : TestForm k H T} {L : ℝ}

theorem proper_exterior (hg : G.Connected) (hc : C ∈ G.properLamanSets H T) :
    (G.contract C).Connected ∧ 0 < (G.edgeSet C)ᶜ.card := by
  obtain ⟨hne,he,_⟩ := G.mem_properLamanSets.mp hc
  have h₂ := G.card_ge_two he
  refine ⟨G.connected_contract C hg (Finset.card_pos.mp (by omega)),?_⟩
  have hx := G.edgeSet_proper hg hne
  have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hx)
  rw [Finset.card_univ] at h
  rw [Finset.card_compl]
  omega

variable (hg : G.Connected) (hc : C ∈ G.properLamanSets H T)
  (hd : 0 < H+T) (ha : IsTestData a) (hL : 0 < L)
include hg hc hd ha hL

theorem insertion_word (q : List (Fin (m+1) × Fin H)) (l : List (Fin k × Fin H))
    (s : ℂ) :
    (G.contract C).insertionAmplitude (G.insertion C (ha.partialJet ρ l) q.get s) L =
      s * edgeValue (G.contract C) (collapse C ∘ ρ) a L
        (outerJets G C ρ T (splitJets G C _ _ (edgeSymbol q l))) := by
  obtain ⟨hF,hm⟩ := proper_exterior G C hg hc
  rw [outerJets_word G C ρ hd (G.mem_properLamanSets.mp hc).2.2,insertion,
    resolveMomentum,← expansion_action]
  generalize expandOperator _ = z
  induction z with
  | nil => simp [insertionAmplitude]
  | cons w z ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,mul_add,map_add,mul_add,← ih,
      edgeValue_wordAction ρ (collapse C) (G.contract C) hF hm hd ha hL]
    simp only [insertionAmplitude,List.map_cons,List.sum_cons,applyOperatorWord,mul_assoc]

end HTProof.Pairing
end
