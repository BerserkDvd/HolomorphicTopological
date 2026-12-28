module

public import HTProof.Fields.IntrinsicPlaneEdge

/-!
# Exterior evaluation preserves the parameter coefficient on the plane
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 185000
open Graph Graph.Defect Operator MvPolynomial Marked
open Graph.Defect.Intrinsic (restrictForm includePlane planeTest extendIndex graphValue_plane planeValue)
variable {ι κ σ J : Type} [LinearOrder σ] {odd : ι → Bool} {h t r s k n m : ℕ}
variable [Fintype σ] [Fintype J] (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (a : Fin k → Label ι κ r) (ρ : Fin k → Fin (n+1)) (F : Graph (n+1) m) (L : ℝ)

omit [Fintype σ] [Fintype J] in
theorem plane_separated (j : Fin k → J) :
    (restrict _ h t r s (ambientTest G A φ ψ)).separated (asJet ∘ a) j =
      (test G.odd A φ ψ).separated a j := by
  unfold TestField.separated TestField.differentials
  have hf := fun i => (trace_test G A φ ψ (a i) (j i)).1
  have hd := fun i => (trace_test G A φ ψ (a i) (j i)).2.1
  simp only [Function.comp_apply,hf,hd]

omit [Fintype J] in
theorem plane_coefficient (j : Fin k → J) :
    (restrict _ h t r s (ambientTest G A φ ψ)).coefficient (asJet ∘ a) j =
      (test G.odd A φ ψ).coefficient a j := by
  unfold TestField.coefficient
  have hd := fun i => (trace_test G A φ ψ (a i) (j i)).2.1
  have hp := fun i => (trace_test G A φ ψ (a i) (j i)).2.2
  simp only [Function.comp_apply,hd,hp]

theorem plane_evaluate (hc : 0 < r+s) (hk : 0 < k)
    (q : List (Fin m × Fin h)) (d : Fin k × Fin h →₀ ℕ) :
    evaluateEdges (ambientTest G A φ ψ) (Prod.fst ∘ asJet ∘ a) ρ Finset.univ F Finset.univ L
        (wordJet (q.map (extendIndex r)).get (liftJets h (asJet ∘ a) (monomial d 1))) =
      (test G.odd A φ ψ).evaluateEdges a ρ F L (wordJet q.get (monomial d 1)) := by
  obtain ⟨u,hu,he,hl⟩ := lift_power (asJet ∘ a) d
  rw [evaluateEdges_apply,TestField.evaluateEdges_apply,hl]
  refine Finset.sum_congr rfl fun j _ => ?_
  let T := ambientTest G A φ ψ
  let x := Prod.fst ∘ asJet ∘ a
  rw [plane_edge F ρ L hc T x j hk,← variablesOf_list d,
    Pairing.edgeValue_wordJet _ _ _ _ ((test G.odd A φ ψ).separated_regular a hk j)]
  by_cases ha : Tangential h t r s T x j
  · rw [params_eq T x j (normalIndex u) ha,hu,he,plane_separated,plane_coefficient]
  · have hz := plane_zero F ρ L T x j q u ha
    rw [hu,he,plane_separated] at hz
    rw [hu,he,plane_separated,hz,zero_smul,zero_smul]

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
