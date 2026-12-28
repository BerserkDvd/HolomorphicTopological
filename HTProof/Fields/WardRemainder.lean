module

public import HTProof.Universal.ProperFaces
public import HTProof.Fields.WardVariation

/-!
# Reduction of D3 to proper insertions

Layer D. Cancel the complete integrated interaction on both
sides and truncate the marked sum using the order of eta.
At bound four there is just one comparison, between proper
collisions on three vertices and marked pairs.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord IntegralSum
open scoped Classical

variable {ι J σ R β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  [Fintype β] {H T : ℕ}
  (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (P : Parameters R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (L : ℝ)

def properOrder (k : ℕ) : Response σ R :=
  value (TestIntegral.properFaces L) (G.connectedOrder φ P.hbar X v c (k+1))

def markedEtaOrder (k : ℕ) : Response σ R :=
  (-1 : ℂ)^(H+T+1) • G.markedOrder φ P X v c (G.etaWord X P.bound)
    (G.etaDegree X v P.bound) (G.etaCoeff P.hbar X v c P.bound) L k

theorem proper_remainder :
    G.effectiveDefect φ P.hbar X v c P.bound L - G.diagonalDefect φ P.hbar X v c P.bound =
      ∑ k ∈ Finset.range (P.bound-3), G.properOrder φ P X v c L k := by
  rw [effectiveDefect,diagonalDefect,← properFaces_eq,expansion,map_add,map_sum]
  have hv (i) : value (TestIntegral.properFaces L) (φ.vertexTerm (c i) (X i)) = 0 := by
    simp [TestField.vertexTerm,TestField.vertexWord,map_sum,value_single,TestIntegral.properFaces]
  rw [Finset.sum_eq_zero (fun i _ => hv i),zero_add,connectedExpansion,map_sum]
  by_cases hb : P.bound ≤ 2
  · simp [show P.bound-2 = 0 by omega,show P.bound-3 = 0 by omega]
  have hz : value (TestIntegral.properFaces L) (G.connectedOrder φ P.hbar X v c 0) = 0 := by
    rw [properFaces_eq]
    simp only [connectedOrder,map_smul,map_sum,G.connectedTerm_two φ P.hbar L,sub_self]
  rw [show P.bound-2 = P.bound-3+1 by omega,Finset.sum_range_succ',hz,add_zero]
  rfl

variable (hd : 0 < H+T)
  (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
  (hc : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i)

include hd hp hc ht

theorem marked_remainder :
    G.etaVariation φ P X v c L - G.diagonalDefect φ P.hbar X v c P.bound =
      ∑ k ∈ Finset.range (P.bound-3), G.markedEtaOrder φ P X v c L k := by
  rw [etaVariation,G.effectiveVariation_eq φ P X v c _ (G.etaDegree X v P.bound) _
    (G.etaWord_parity X v P.bound hd hp)
    (G.etaCoeff_reflect P.hbar X v c P.bound P.parity P.even ht),smul_add,
    smul_smul,← pow_add,← two_mul,(even_two_mul _).neg_one_pow,one_smul,
    G.diagonalDefect_eq_eta φ P.hbar X v c P.bound hd,add_sub_cancel_left,Finset.smul_sum]
  change (∑ k ∈ Finset.range (P.bound+1-2), G.markedEtaOrder φ P X v c L k) = _
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro k _ hk
  rw [Finset.mem_range] at hk
  rw [markedEtaOrder, G.markedOrder_cutoff φ P X v c _ _ _ L k hc
    (G.etaCoeff_mem P.hbar X v c P.bound hc)
    (P.nil_of_le (by omega : P.bound ≤ k+3)),
    smul_zero]

theorem ward_remainder :
    G.effectiveDefect φ P.hbar X v c P.bound L - G.etaVariation φ P X v c L =
      ∑ k ∈ Finset.range (P.bound-3),
        (G.properOrder φ P X v c L k - G.markedEtaOrder φ P X v c L k) := by
  rw [Finset.sum_sub_distrib,← G.proper_remainder φ P X v c L,
    ← G.marked_remainder φ P X v c L hd hp hc ht,sub_sub_sub_cancel_right]

theorem ward_cubic_iff (hb : P.bound = 4) :
    G.effectiveDefect φ P.hbar X v c P.bound L = G.etaVariation φ P X v c L ↔
      G.properOrder φ P X v c L 0 = G.markedEtaOrder φ P X v c L 0 := by
  rw [← sub_eq_zero,G.ward_remainder φ P X v c L hd hp hc ht,
    show P.bound-3 = 1 by omega,Finset.sum_range_one,sub_eq_zero]

end HTProof.Pairing.Operator.PairingData
end
