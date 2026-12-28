module

public import HTProof.Fields.TransportEdges
public import HTProof.Fields.ExteriorEvaluation

/-!
# Graph symmetries on surviving jets

Layer F, for F1 and D3. Relabel the vertices and reorder or turn
the edges. Keep the surviving letters in their original order.
No momentum conservation condition on the test field is needed.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph MvPolynomial
open scoped Classical

variable {ι σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  {odd : ι → Bool} {H T n m m' k : ℕ}
  (φ : TestField odd H T σ J) (a : Fin k → ι) (ρ : Fin k → Fin (n+1))
  (G : Graph (n+1) m) (L : ℝ)

theorem edgeValue_vertices (b : TestForm k H T) (π : Equiv.Perm (Fin (n+1)))
    (U : EdgeJets m (Fin k) H) :
    edgeValue (G.permVertices π) (π ∘ ρ) b L U =
      permSign π (H+T) * edgeValue G ρ b L U := by
  induction U using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add,map_add,h,h',mul_add]
  | monomial p c =>
    rw [show monomial p c = c • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,edgeValue_monomial,edgeValue_monomial,WL_permOwner,permSign,
      smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem TestField.exterior_vertices (π : Equiv.Perm (Fin (n+1)))
    (U : Jets (Letter m (Fin k)) H) :
    φ.exteriorValue a (π ∘ ρ) (G.permVertices π) L U =
      permSign π (H+T) • φ.exteriorValue a ρ G L U := by
  simp only [exteriorValue,LinearMap.comp_apply,AlgHom.toLinearMap_apply,evaluateEdges_apply,
    edgeValue_vertices,Finset.smul_sum,mul_smul]

theorem TestField.exterior_edges (hk : 0 < k) (hd : 0 < H+T) (S : Finset (Fin m))
    (F : Graph (n+1) m') (e : Fin m ≃ Fin m')
    (hs : ∀ i, F.src (e i) = (G.orient S).src i)
    (ht : ∀ i, F.tgt (e i) = (G.orient S).tgt i)
    (U : Jets (Letter m (Fin k)) H) :
    φ.exteriorValue a ρ F L
      (rename (Prod.map (moveSlots e (Equiv.refl _)) id)
        (rename (Prod.map (swapEnds S) id) U)) =
    (edgeOrder e (H+T) * orientation S (H+T)) • φ.exteriorValue a ρ G L U := by
  have he : m = m' := by simpa using Fintype.card_congr e
  subst m'
  have hf : F = (G.orient S).permEdges e.symm := by
    have h₁ : F.src = (G.orient S).src ∘ e.symm := funext fun i => by
      simpa using hs (e.symm i)
    have h₂ : F.tgt = (G.orient S).tgt ∘ e.symm := funext fun i => by
      simpa using ht (e.symm i)
    cases F
    simp only at h₁ h₂
    subst_vars
    rfl
  subst F
  simp only [exteriorValue,LinearMap.comp_apply,AlgHom.toLinearMap_apply,evaluateEdges_apply,
    transport_differences,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [edgeValue_transport _ _ _ _ _ _ (φ.separated_regular a hk j) hd,mul_smul]

end HTProof.Pairing
end
