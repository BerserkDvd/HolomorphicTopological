module

public import HTProof.Fields.IntrinsicPlaneEvaluate
public import HTProof.Fields.IntrinsicPlaneSymbol

/-!
# The amplitude of a graph on the defect in terms of the derivatives of all letters

Layer F, for statement D8 of `SPEC.md`, section 7. Let all vertices of a graph be on the defect. If
all edges are defect edges, the amplitude at the scale `L`, as a function of the derivatives of all
letters along the defect, is that of the theory on the defect (`plane_exterior`). If an edge is not
a defect edge, the amplitude is zero (`unsupported_exterior`), because the propagator of the bulk
between two points of the defect is zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 200000
open Graph Graph.Defect Operator MvPolynomial Marked
open Graph.Defect.Intrinsic (restrictForm includePlane planeTest extendIndex graphValue_plane planeValue)
variable {ι κ σ J : Type} [LinearOrder σ] {odd : ι → Bool} {h t r s k n m : ℕ}
variable [Fintype σ] [Fintype J] (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (a : Fin k → Label ι κ r) (ρ : Fin k → Fin (n+1)) (F : Graph (n+1) m) (L : ℝ)

/-- **The amplitude of a graph with all vertices and edges on the defect**, as a function of a
polynomial `P` in the derivatives of all letters along the defect. The normal derivatives of the
letters `a` which are not paired are a factor on the left side. -/
theorem plane_exterior (hc : 0 < r+s) (hk : 0 < k) (P : Jets (Letter m (Fin k)) h) :
    exteriorValue (ambientTest G A φ ψ) (Prod.fst ∘ asJet ∘ a) ρ Finset.univ F Finset.univ L
        (rename (fun i => (Sum.inr (Sum.inr i.1),i.2)) (tensorJets (normalMonomial h ∘ asJet ∘ a)) *
          rename (extendDir r) P) =
      (test G.odd A φ ψ).exteriorValue a ρ F L P := by
  have he : (differences m (Fin k) (h+r)).comp
      (rename fun i : Fin k × Fin (h+r) => (Sum.inr (Sum.inr i.1),i.2)) =
      rename (fun i => (Sum.inr i.1,i.2)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [differences]
  simp only [exteriorValue,TestField.exteriorValue,LinearMap.comp_apply,
    AlgHom.toLinearMap_apply,map_mul,differences_extend]
  rw [← AlgHom.comp_apply,he]
  generalize differences _ _ _ P = Q
  induction Q using MvPolynomial.induction_on' with
  | add Q U hQ hU => rw [map_add,mul_add,map_add,map_add,hQ,hU]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,mul_smul_comm,map_smul,map_smul]
    congr 1
    have hq : monomial d (1 : ℂ) = wordJet (shiftWord d).get (variablesOf (freeWord d)) := by
      rw [← Pairing.edgeSymbol_eq,← differences_withEdges,← edgeLift_monomial,differences_lift]
    obtain ⟨u,hu,_⟩ := variablesOf_monomial (freeWord d)
    rw [hq,rename_word,hu,← plane_evaluate G A φ ψ a ρ F L hc hk]
    rw [wordJet,wordJet,liftJets,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
      LinearMap.mulRight_apply,map_mul (rename _),mul_comm _ (rename _ (tensorJets _)),← mul_assoc]
    rfl

/-- If all vertices are on the defect and not all edges are defect edges, the amplitude is zero. -/
theorem unsupported_exterior (T : TestField odd (h+r) (t+s) σ J) (x : Fin k → ι)
    (E : Finset (Fin m)) (hc : 0 < r+s) (hk : 0 < k) (he : E ≠ Finset.univ)
    (P : Jets (Letter m (Fin k)) (h+r)) :
    exteriorValue T x ρ Finset.univ F E L P = 0 := by
  have had : E ⊆ F.edgeSet Finset.univ := by
    intro i _
    simp [Graph.mem_edgeList]
  rw [exteriorValue,LinearMap.comp_apply,AlgHom.toLinearMap_apply,evaluateEdges_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  suffices hz : edgeValue Finset.univ F E ρ (T.separated x j) L (differences _ _ _ P) = 0 by
    rw [hz,zero_smul]
  generalize differences _ _ _ P = Q
  induction Q using MvPolynomial.induction_on' with
  | add Q U hQ hU => rw [map_add,hQ,hU,add_zero]
  | monomial d c =>
    let b : Probe (n+1) h t r s := ⟨_,(T.separated_regular x hk j).partialJet ρ (freeWord d)⟩
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,edgeValue_monomial]
    have hz := graphValue_plane _ F E L (shiftWord d) b rfl had hc
    rw [planeValue,dite_eq_right (fun h => he h.1)] at hz
    exact (congrArg (c • ·) hz).trans (smul_zero _)

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
