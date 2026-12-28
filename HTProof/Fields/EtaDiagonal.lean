module

public import HTProof.Fields.EffectiveWard
public import HTProof.Fields.DiagonalMatching
public import HTProof.Fields.EtaOutput

/-!
# The small-scale defect is the integrated eta interaction

Layer D, for D3 and D4 on finite presentations. Use precisely
the words and coefficients presenting eta in D1. If a test
field detects this interaction, its effective defect is nonzero
at every sufficiently small positive scale.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open TensorProduct IntegralSum Filter Topology
open scoped Classical

variable {ι R σ J β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ]
  [Fintype J] [Fintype β] {H T : ℕ}
  (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (b : ℕ)
  (hd : 0 < H+T)

include hd

theorem diagonalDefect_eq_eta :
    G.diagonalDefect φ h X v c b =
      G.interaction φ (G.etaWord X b) (G.etaCoeff h X v c b) := by
  have hz (i) : value TestIntegral.diagonal (φ.vertexTerm (c i) (X i)) = 0 := by
    simp [TestField.vertexTerm,TestField.vertexWord,map_sum,value_single,TestIntegral.diagonal]
  rw [diagonalDefect,expansion,map_add,map_sum,Finset.sum_eq_zero (fun i _ => hz i),zero_add,
    connectedExpansion,← Fin.sum_univ_eq_sum_range,map_sum,interaction,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [connectedOrder,map_smul,map_sum,Finset.smul_sum,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_sum,← G.bracket_diagonal φ h (X ∘ e) (v ∘ e) (c ∘ e) hd,
    interaction,Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => (TensorProduct.tmul_smul _ _ _).symm

theorem tendsto_defect_eta {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N) :
    Tendsto (fun L => p (G.effectiveDefect φ h X v c b L)) (𝓝[>] 0)
      (𝓝 (p (G.interaction φ (G.etaWord X b) (G.etaCoeff h X v c b)))) := by
  rw [← G.diagonalDefect_eq_eta φ h X v c b hd]
  exact G.tendsto_effectiveDefect φ h X v c b p hd

theorem defect_near_zero
    (hn : G.interaction φ (G.etaWord X b) (G.etaCoeff h X v c b) ≠ 0) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), G.effectiveDefect φ h X v c b L ≠ 0 := by
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
  filter_upwards [(G.tendsto_defect_eta φ h X v c b hd p).eventually
    (isOpen_ne.mem_nhds hp)] with L hL
  intro he
  exact hL (by rw [he,map_zero])

theorem integrated_eta_zero
    (hz : ∃ᶠ L in 𝓝[>] (0 : ℝ), G.effectiveDefect φ h X v c b L = 0) :
    G.interaction φ (G.etaWord X b) (G.etaCoeff h X v c b) = 0 := by
  by_contra hn
  exact hz (G.defect_near_zero φ h X v c b hd hn)

end HTProof.Pairing.Operator.PairingData
end
