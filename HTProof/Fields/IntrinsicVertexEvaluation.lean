module

public import HTProof.Fields.IntrinsicVertexMatching
public import HTProof.Fields.IntrinsicResidual

/-!
# The ordered mixed amplitude is invariant under simultaneous vertex exchange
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

omit he in
def evaluate (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) :=
  amplitude G A φ ℏ L D (collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ)
    (JetWord.owner x) (JetWord.labels x) (tensorJets (jets x))

theorem permute (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
    (hp : Profile (degree (Sum.elim G.odd A.odd) ∘ x) u (profile D h t r s)) (hr : SuperCommutes u c) :
    evaluate G A φ ℏ L E (x ∘ π.symm) (u ∘ π.symm) (c ∘ π.symm) =
      evaluate G A φ ℏ L D x u c := by
  have ha (i) : Reads (π ∘ JetWord.owner x) (JetWord.labels x) (jets x) i
      ((x ∘ π.symm) i) := by
    refine ⟨place x (π.symm i),place_strict x _,?_,labels_place x _,jets_place x _,?_⟩
    · simp [owner_place]
    · intro j hj
      exact place_surj x ((Equiv.eq_symm_apply π).mpr hj)
  rw [evaluate,evaluate,← amplitude_reads G A φ ℏ L E hG hA hd _ _ _ _ _ ha,
    Marked.parameters _ _ _ _ π hp hr,amplitude,amplitude,LinearMap.sum_apply,LinearMap.sum_apply,
    ← Equiv.sum_comp (relabel π (JetWord.owner x)),Function.comp_assoc]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [match_vertices G A φ ℏ L D E π he,count_owner,matching_eq,matching_eq]
  split
  · rw [mul_smul_comm,TensorProduct.tmul_smul,smul_comm]
  · rw [smul_zero]

end HTProof.Pairing.Defect.Intrinsic.Volume
end
