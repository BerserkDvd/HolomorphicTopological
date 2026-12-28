module

public import HTProof.Fields.IntrinsicVertexExterior
public import HTProof.Fields.IntrinsicReindexAmplitude
public import HTProof.Fields.IntrinsicConfinement

/-!
# Transport the colors, pairings and vertex phase of one matching
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 195000
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
open HTProof.Pairing.Defect.Intrinsic.Momentum
variable {n m k h t r s l : ℕ}
variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D E : Finset (Fin (n+1))) (π : Equiv.Perm (Fin (n+1)))
  (he : ∀ i, π i ∈ E ↔ i ∈ D)

include he


theorem vertex_phase (F : Finset (Fin m)) (face : ℕ) :
    sign E F face h t r s = sign D F face h t r s := by
  have hcard : E.card = D.card := by
    have eh : E = D.map π.toEmbedding := by
      ext j
      obtain ⟨i,rfl⟩ := π.surjective j
      simp [he]
    rw [eh,Finset.card_map]
  simp only [sign,bulkPhase,countPhase,reducedBulk,Finset.card_compl,hcard,
    ← Finset.card_pos]

theorem match_vertices (b : R) (w : Fin l → Fin (n+1)) (a : Fin l → ι ⊕ κ)
    (U : Jets (Fin l) (h+r)) (p : Matching w) :
    matching G A φ ℏ L E b a (relabel π w p) U =
      (fieldMove (count (oddPlaces (Sum.elim G.odd A.odd) a) w) π * fieldMove (profile D h t r s) π) •
        matching G A φ ℏ L D b a p U := by
  have hh : (graph (relabel π w p)).Connected ↔ (graph p).Connected := by
    rw [graph_relabel]
    refine ⟨fun h => ?_,fun h => h.permVertices π⟩
    have h' := h.permVertices π⁻¹
    erw [← permVertices_mul (graph p) π⁻¹ π,inv_mul_cancel,permVertices_one] at h'
    exact h'
  rw [matching_eq,matching_eq,hh]
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  · have hp' : (graph p).Connected ∧ 0 < (unused (relabel π w p)).card := hp
    have hz : colors E (π ∘ w) a (relabel π w p) = colors D w a p := by
      ext i
      erw [colors,colors,Finset.mem_filter,Finset.mem_filter]
      change (_ ∧ intrinsicEdge E (π ∘ w) a (label p i)) ↔ _
      simp only [intrinsicEdge,internal,Function.comp_apply,he]
      rfl
    have hpair : pair G A E (π ∘ w) a = pair G A D w a := by
      funext e
      have hi : internal (π ∘ w) E e ↔ internal w D e := by
        simp only [internal,Function.comp_apply,he]
      by_cases h : internal w D e
      · simp only [pair,h,hi.mpr h,ite_true]
      · simp only [pair,h,mt hi.mp h,ite_false]
    rw [ite_eq_left hp',ite_eq_left hp,hz,hpair,wickFactor_mixed,graph_relabel]
    erw [vertex_phase D E π he (colors D w a p) 0]
    change (sign D (colors D w a p) 0 h t r s *
      (fieldMove (count (oddPlaces (Sum.elim G.odd A.odd) a) w) π *
        wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p)) •
      (Transfer.exteriorValue φ (a ∘ freeLabel p) (π ∘ freeOwner p) E ((graph p).permVertices π)
        (colors D w a p) L (arrange p U) ⊗ₜ[ℂ] (ℏ ^ loops (n+1) p.val.card * b)) = _
    rw [Transfer.exterior_vertices φ L D E π he _ _ _ _ (allowed D w a p),
      ← TensorProduct.smul_tmul',smul_smul,smul_smul]
    congr 1
    ring
  · have hp' : ¬ ((graph p).Connected ∧ 0 < (unused (relabel π w p)).card) := hp
    rw [ite_eq_right hp',ite_eq_right hp,smul_zero]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
