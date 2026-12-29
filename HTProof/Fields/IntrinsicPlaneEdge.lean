module

public import HTProof.Fields.IntrinsicPlaneJets
public import HTProof.Fields.IntrinsicVolumeRelabel
public import HTProof.Universal.AmplitudeRules
public import HTProof.Universal.IntrinsicPlaneValue

/-!
# The amplitude of a graph on the defect for one test form

Layer F, for statement D8 of `SPEC.md`, section 7. Let all vertices of a graph be on the defect, let
all edges be defect edges, and let the derivatives in their shifts be along the defect. For the test
form of some letters with derivatives, the amplitude at the scale `L` is that of the same graph in
the theory on the defect, for the restricted test field (`plane_edge`). This amplitude is zero if a
differential of the test form is normal to the defect (`plane_zero`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 195000
open Graph Graph.Defect Operator MvPolynomial Marked
open Graph.Defect.Intrinsic (restrictForm includePlane planeTest extendIndex graphValue_plane planeValue)
variable {ι κ σ J : Type} [LinearOrder σ] {odd : ι → Bool} {h t r s k n m : ℕ}

/-- A monomial in the derivatives along the defect, times the normal derivatives of the letters `a`,
is a monomial `u` in the derivatives of the bulk. -/
theorem lift_power (a : Fin k → Jet ι r) (d : Fin k × Fin h →₀ ℕ) :
    ∃ u : Fin k × Fin (h+r) →₀ ℕ, tangentIndex u = d ∧
      jetLabels (Prod.fst ∘ a) (normalIndex u) = a ∧
      liftJets h a (monomial d 1) = monomial u 1 := by
  let u : Fin k × Fin (h+r) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => Fin.append (fun b => d (i.1,b)) (a i.1).2 i.2)
  have ht : tangentIndex u = d := by
    ext i
    simp [tangentIndex,u]
  have hn (i : Fin k) (b : Fin r) : u (i,Fin.natAdd h b) = (a i).2 b := by
    simp [u]
  refine ⟨u,ht,?_,?_⟩
  · funext i
    exact Prod.ext rfl (funext (hn i))
  rw [← tensor_separate d,← tensor_separate u,lift_tensor]
  apply congrArg tensorJets
  funext i
  unfold Pairing.separate normalMonomial
  rw [Fin.prod_univ_add,map_prod]
  simp [u]

variable (F : Graph n m) (ρ : Fin k → Fin n) (L : ℝ) (hc : 0 < r+s)
  (φ : TestField odd (h+r) (t+s) σ J) (x : Fin k → ι) (j : Fin k → J)

include hc in
/-- **The amplitude of a graph with all vertices and edges on the defect** for one test form is the
amplitude in the theory on the defect for the restricted test field. -/
theorem plane_edge (hk : 0 < k) (q : List (Fin m × Fin h)) (d : Fin k × Fin (h+r) →₀ ℕ) :
    edgeValue Finset.univ F Finset.univ ρ (φ.separated x j) L
        (wordJet (q.map (extendIndex r)).get (monomial d 1)) =
      F.WL (partialJet ρ (Finsupp.toMultiset (tangentIndex d)).toList
        ((restrict odd h t r s φ).separated (jetLabels x (normalIndex d)) j)) q.get L := by
  have he : (Finset.univ : Finset (Fin m)) ⊆ F.edgeSet Finset.univ := by
    intro i _
    simp [Graph.mem_edgeList]
  have hh : (Finset.univ : Finset (Fin m)) = Finset.univ ∧
      ∃ w : List (Fin m × Fin h), w.map (extendIndex r) = q.map (extendIndex r) := ⟨rfl,q,rfl⟩
  have hi : Function.Injective (extendIndex (h := h) (n := m) r) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    simpa [extendIndex] using e
  have hq : hh.2.choose = q := List.map_injective_iff.mpr hi hh.2.choose_spec
  let b : Probe n h t r s := ⟨_,(φ.separated_regular x hk j).partialJet ρ
    (Finsupp.toMultiset d).toList⟩
  have ht : planeTest b = partialJet ρ (Finsupp.toMultiset (tangentIndex d)).toList
      ((restrict odd h t r s φ).separated (jetLabels x (normalIndex d)) j) :=
    funext (restrict_jets φ x j ρ d)
  rw [← variablesOf_list,edgeValue_wordJet _ _ _ _ _ _ (φ.separated_regular x hk j)]
  exact (graphValue_plane _ F _ L _ b rfl he hc).trans (by rw [planeValue,dite_eq_left hh,hq,ht])

/-- If a differential of the test form is normal to the defect, the amplitude in the theory on the
defect is zero. -/
theorem plane_zero (q : List (Fin m × Fin h)) (d : Fin k × Fin (h+r) →₀ ℕ)
    (ha : ¬ Tangential h t r s φ x j) :
    F.WL (partialJet ρ (Finsupp.toMultiset (tangentIndex d)).toList
        ((restrict odd h t r s φ).separated (jetLabels x (normalIndex d)) j)) q.get L = 0 := by
  suffices he : partialJet ρ (Finsupp.toMultiset (tangentIndex d)).toList
      ((restrict odd h t r s φ).separated (jetLabels x (normalIndex d)) j) = 0 by
    rw [he,F.WL_zero_test]
  funext z
  rw [← restrict_jets φ x j ρ d,TestField.separated,
    separated_many ρ _ (fun i => φ.smooth _ _) (fun i => φ.compact _ _),
    map_smul,restrict_partial,restrict_zero φ x j ha,map_zero,smul_zero]
  rfl

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
