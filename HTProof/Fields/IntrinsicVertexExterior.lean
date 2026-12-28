module

public import HTProof.Fields.IntrinsicVertexVolume
public import HTProof.Fields.IntrinsicVolumeDescent
public import HTProof.Fields.DefectPermute

/-!
# Vertex signs in mixed exterior amplitudes
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 195000
open Operator Graph Graph.Defect Koszul MvPolynomial
variable {n m k h t r s : ℕ} {ι σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
variable (D E : Finset (Fin n)) (π : Equiv.Perm (Fin n))
  (he : ∀ i, π i ∈ E ↔ i ∈ D)

include he in
theorem edge_vertices (A : Graph n m) (ρ : Fin k → Fin n) (a : TestForm k (h+r) (t+s))
    (F : Finset (Fin m)) (hf : F ⊆ A.edgeSet D) (L : ℝ) (U : EdgeJets m (Fin k) (h+r)) :
    edgeValue E (A.permVertices π) F (π ∘ ρ) a L U =
      fieldMove (profile D h t r s) π * edgeValue D A F ρ a L U := by
  induction U using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,mul_add]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,edgeValue_monomial,edgeValue_monomial,← partialJet_twice,
      ← permForm_eq_partialJet,Momentum.mixed_vertices D E π he A F _ _ hf,Marked.vertex_sign,mul_smul_comm]


variable {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (L : ℝ)
  (T U : Finset (Fin (n+1))) (e : Equiv.Perm (Fin (n+1)))
  (hv : ∀ i, e i ∈ U ↔ i ∈ T)
include hv in
theorem exterior_vertices (a : Fin k → ι) (ρ : Fin k → Fin (n+1)) (A : Graph (n+1) m)
    (F : Finset (Fin m)) (hf : F ⊆ A.edgeSet T) (P : Jets (Letter m (Fin k)) (h+r)) :
    exteriorValue φ a (e ∘ ρ) U (A.permVertices e) F L P =
      fieldMove (profile T h t r s) e • exteriorValue φ a ρ T A F L P := by
  simp only [exteriorValue,LinearMap.comp_apply,evaluateEdges_apply,
    edge_vertices T U e hv _ _ _ F hf L,mul_smul,Finset.smul_sum]

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
