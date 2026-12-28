module

public import HTProof.Fields.EdgeDiagonal

/-!
# The integrated bracket of a tuple

Layer F, for D3. Sum the whole-graph contribution over connected
matchings. Passing to the presentation of the bracket omits all
outputs zero modulo total derivatives, including the vacuum.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open TensorProduct JetWord Graph IntegralSum
open scoped Classical

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ]
  [Fintype J] {H T n : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J)
  (h : R) (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)

theorem connectedTerm_diagonal (hd : 0 < H+T) (p : Matching (JetWord.owner x)) :
    value TestIntegral.diagonal (G.connectedTerm φ h x t r p) =
      φ.integrateJets (labels x ∘ freeLabel p)
        (G.outputPolynomial (labels x) p (tensorJets (jets x))) ⊗ₜ[ℂ] G.matchWeight x t r h p := by
  unfold connectedTerm outputPolynomial
  by_cases ha : (graph p).Connected ∧ 0 < (unused p).card
  · rw [dite_eq_left ha,map_smul,TestField.edgePolynomial_diagonal]
    change _ • (diagonal _ _ • (φ.integrateJets _ (wickJet p T (tensorJets (jets x))) ⊗ₜ[ℂ] _)) = _
    split
    · rw [map_smul,← TensorProduct.smul_tmul',smul_comm,smul_smul]
    · rename_i hno
      have he : ¬(p.val.Nonempty ∧ (graph p).Laman H T) :=
        fun hp => hno ⟨hp.1,hp.2,Finset.card_pos.mp ha.2⟩
      rw [wickJet_off_laman p _ he,map_zero,zero_tmul,smul_zero,smul_zero]
  · have hn : ¬(p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty) :=
      fun hp => ha ⟨hp.2.1.connected hd (Finset.card_pos.mpr hp.1),Finset.card_pos.mpr hp.2.2⟩
    rw [dite_eq_right ha,ite_eq_right hn,map_zero,map_zero,zero_tmul]

theorem inactive_diagonal (hd : 0 < H+T) (p : Matching (JetWord.owner x))
    (hp : p ∉ G.activeMatches x) :
    value TestIntegral.diagonal (G.connectedTerm φ h x t r p) = 0 := by
  by_cases hk : 0 < (unused p).card
  · rw [G.active_iff,not_not] at hp
    rw [G.connectedTerm_diagonal φ h x t r hd,← TestField.integrateClass_apply _ _ hk,
      outputPolynomial_class,hp,map_zero,zero_tmul]
  · simp [connectedTerm,hk]

theorem active_diagonal (hd : 0 < H+T) (p : G.activeMatches x) :
    ∑ m : (G.activePolynomial x p).support,
      φ.integrateWord (G.matchWord x ⟨p,m⟩) ⊗ₜ[ℂ] G.matchCoeff x t r h ⟨p,m⟩ =
    value TestIntegral.diagonal (G.connectedTerm φ h x t r p.val) := by
  rw [G.connectedTerm_diagonal φ h x t r hd]
  conv_rhs => rw [← separate_sum (G.outputPolynomial (labels x) p.val (tensorJets (jets x))),
    map_sum,TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [TestField.integrateWord_eq,map_smul,TensorProduct.smul_tmul]
  rfl

theorem bracket_diagonal (hd : 0 < H+T) :
    G.interaction φ (G.matchWord x) (G.matchCoeff x t r h) =
      ∑ p, value TestIntegral.diagonal (G.connectedTerm φ h x t r p) := by
  rw [interaction,Fintype.sum_sigma]
  simp_rw [G.active_diagonal φ h x t r hd]
  rw [Finset.sum_coe_sort (G.activeMatches x) (fun p =>
    value TestIntegral.diagonal (G.connectedTerm φ h x t r p))]
  exact Finset.sum_subset (Finset.subset_univ _) fun p _ => G.inactive_diagonal φ h x t r hd p

end HTProof.Pairing.Operator.PairingData
end
