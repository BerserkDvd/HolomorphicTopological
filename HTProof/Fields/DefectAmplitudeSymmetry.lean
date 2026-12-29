module

public import HTProof.Fields.DefectPermute
public import HTProof.Fields.DefectResidual

/-!
# The amplitude after a permutation of the vertices

Layer F, for the statements D2 and D3 of `SPEC.md` with a defect (section 7). The sum over the
matchings of given words at the vertices does not change if the vertices are permuted, together with
their words, their coefficients and the set of the vertices on the defect (`permute`). The total
parity of a word and its coefficient has to be the one of the dimension of the plane of its vertex,
and the propagator has to be graded symmetric. In the proof the integral of a graph changes by the
sign for the permutation of the volume forms, and the product of the coefficients by the same sign
(`DefectPermute.lean`).
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct Koszul Operator JetWord Pairing.Defect
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s l : ℕ}

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  (G : PairingData ι (h+r) (t+s)) (φ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (L : Λ) (D E : Finset (Fin (n+1))) (π : Equiv.Perm (Fin (n+1)))
  (he : ∀ i, π i ∈ E ↔ i ∈ D)

include he

/-- The integral of a graph with letters at its vertices, after a permutation `π` of the vertices,
changes by the sign for the permutation of their volume forms. -/
theorem exterior_vertices (a : Fin k → ι) (ρ : Fin k → Fin (n+1)) (A : Graph (n+1) m)
    (P : Jets (Letter m (Fin k)) (h+r)) :
    exteriorValue φ a (π ∘ ρ) E (A.permVertices π) L P =
      fieldMove (width D h t r s) π • exteriorValue φ a ρ D A L P := by
  simp only [exteriorValue,LinearMap.comp_apply,evaluateEdges_apply,
    edge_vertices D E π he _ _ _ L,mul_smul,Finset.smul_sum]

/-- The contribution of a matching after a permutation `π` of the vertices changes by the signs for
the permutation of the letters and of the volume forms. -/
theorem match_vertices (b : R) (w : Fin l → Fin (n+1)) (a : Fin l → ι)
    (U : Jets (Fin l) (h+r)) (p : Matching w) :
    matchingAmplitude G φ ℏ L E b a (relabel π w p) U =
      (fieldMove (count (oddPlaces G.odd a) w) π * fieldMove (width D h t r s) π) •
        matchingAmplitude G φ ℏ L D b a p U := by
  have hh : (graph (relabel π w p)).Connected ↔ (graph p).Connected := by
    rw [graph_relabel]
    refine ⟨fun h => ?_,fun h => h.permVertices π⟩
    have h' := h.permVertices π⁻¹
    erw [← permVertices_mul (graph p) π⁻¹ π,inv_mul_cancel,permVertices_one] at h'
    exact h'
  rw [matchingAmplitude_eq,matchingAmplitude_eq,hh]
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  · have hp' : (graph p).Connected ∧ 0 < (unused (relabel π w p)).card := hp
    rw [ite_eq_left hp',ite_eq_left hp,wickFactor_mixed]
    change (fieldMove (count (oddPlaces G.odd a) w) π *
      wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p) •
      (exteriorValue φ (a ∘ freeLabel p) (π ∘ freeOwner p) E ((graph p).permVertices π)
        L (arrange p U) ⊗ₜ[ℂ] (ℏ ^ loops (n+1) p.val.card * b)) = _
    rw [exterior_vertices G φ L D E π he,← TensorProduct.smul_tmul',smul_smul,smul_smul,
      mul_right_comm]
  · have hp' : ¬ ((graph p).Connected ∧ 0 < (unused (relabel π w p)).card) := hp
    rw [ite_eq_right hp',ite_eq_right hp,smul_zero]

omit he in
/-- The sum over the matchings of the words `x 0, …, x n`, with the coefficients `c v` of parities
`u v`. Here `D` is the set of the vertices on the defect. -/
def evaluate (x : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) :=
  amplitude G φ ℏ L D (collect (degree G.odd ∘ x) u c Finset.univ)
    (JetWord.owner x) (JetWord.labels x) (tensorJets (jets x))

/-- **The sum over the matchings does not depend on the order of the vertices.** The words, the
coefficients and the vertices on the defect are permuted by `π`. -/
theorem permute (hG : G.fields.Compatible) (hc : 0 < r+s)
    (x : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (hp : Profile (degree G.odd ∘ x) u (width D h t r s)) (hr : SuperCommutes u c) :
    evaluate G φ ℏ L E (x ∘ π.symm) (u ∘ π.symm) (c ∘ π.symm) =
      evaluate G φ ℏ L D x u c := by
  have ha (i) : Reads (π ∘ JetWord.owner x) (JetWord.labels x) (jets x) i
      ((x ∘ π.symm) i) := by
    refine ⟨place x (π.symm i),place_strict x _,?_,labels_place x _,jets_place x _,?_⟩
    · simp [owner_place]
    · intro j hj
      exact place_surj x ((Equiv.eq_symm_apply π).mpr hj)
  rw [evaluate,evaluate,← amplitude_reads G φ ℏ L E hG hc _ _ _ _ _ ha,
    parameters _ _ _ _ π hp hr,amplitude,amplitude,LinearMap.sum_apply,LinearMap.sum_apply,
    ← Equiv.sum_comp (relabel π (JetWord.owner x)),Function.comp_assoc]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [match_vertices G φ ℏ L D E π he,count_owner,matchingAmplitude_eq,matchingAmplitude_eq]
  split
  · rw [mul_smul_comm,TensorProduct.tmul_smul,smul_comm]
  · rw [smul_zero]

end HTProof.Pairing.Marked
end
