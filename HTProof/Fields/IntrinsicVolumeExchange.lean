module

public import HTProof.Fields.IntrinsicVolumeRelabel

/-!
# The amplitude with its sign for other numbers of the edges and letters

Layer F, for statement D8 of `SPEC.md`, section 7. Let the edges of a graph be renumbered by `e`
without a change of their directions, and the letters which are not paired by `τ`. The amplitude at
the scale `L`, as a function of the derivatives of all letters and times the sign of the graph,
changes by the sign `suspendedOrder` of `e` and by the sign of the permutation of the odd letters by
`τ` (`exterior_move`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 750000

open MvPolynomial Graph Graph.Defect TensorProduct Marked HTProof.Pairing.Defect.Intrinsic.Momentum
variable {n m k m' k' h t r s : ℕ}
variable {ι σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι)
  (ρ : Fin k → Fin (n+1)) (D : Finset (Fin (n+1))) (G : Graph (n+1) m)
  (E : Finset (Fin m)) (L : ℝ) (hk : 0 < k) (had : E ⊆ G.edgeSet D)
  (F : Graph (n+1) m') (K : Finset (Fin m')) (e : Fin m ≃ Fin m')
  (hs : ∀ i, F.src (e i) = G.src i) (ht : ∀ i, F.tgt (e i) = G.tgt i)
  (heq : ∀ i, e i ∈ K ↔ i ∈ E)
include hk had hs ht heq

/-- The amplitude with the sign of the graph after a renumbering of the edges. -/
theorem exterior_edges (U : Jets (Letter m (Fin k)) (h+r)) :
    (suspendedOrder E e h t r s * sign D K 0 h t r s) •
      exteriorValue φ a ρ D F K L
        (rename (Prod.map (moveSlots e (Equiv.refl _)) id)
          (rename (Prod.map (swapEnds ∅) id) U)) =
    sign D E 0 h t r s • exteriorValue φ a ρ D G E L U := by
  have he : m = m' := by simpa using Fintype.card_congr e
  subst m'
  have hf : F = G.permEdges e.symm := by
    have h₁ : F.src = G.src ∘ e.symm := funext fun i => by
      simpa using hs (e.symm i)
    have h₂ : F.tgt = G.tgt ∘ e.symm := funext fun i => by
      simpa using ht (e.symm i)
    cases F
    simp only at h₁ h₂
    subst_vars
    rfl
  subst F
  simp only [exteriorValue,LinearMap.comp_apply,AlgHom.toLinearMap_apply,evaluateEdges_apply,
    transport_differences,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul,smul_smul,edgeValue_transport _ _ _ _ _ _
    (φ.separated_regular a hk j) _ _ heq had]

/-- **The amplitude with the sign of the graph after a renumbering of the edges and of the remaining
letters.** `F` is the renumbered graph, and `K` is the set of its defect edges. -/
theorem exterior_move
    (τ : Fin k ≃ Fin k') (b : Fin k' → ι) (ρ₂ : Fin k' → Fin (n+1))
    (hb : ∀ i, b (τ i) = a i) (hr : ∀ i, ρ₂ (τ i) = ρ i)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    (suspendedOrder E e h t r s * sign D K 0 h t r s) •
      exteriorValue φ b ρ₂ D F K L (rename (Prod.map (moveSlots e τ) id)
        (rename (Prod.map (swapEnds ∅) id) U)) =
    letterSign (oddPlaces odd a) τ • (sign D E 0 h t r s • exteriorValue φ a ρ D G E L U) := by
  rw [← exterior_edges φ a ρ D G E L hk had F K e hs ht heq,smul_comm (letterSign _ _),
    ← exterior_free φ a ρ D F K L hk τ b ρ₂ hb hr]
  conv_rhs => arg 2; arg 2; rw [rename_rename]
  have he : Prod.map (moveSlots (Equiv.refl _) τ) (id : Fin (h+r) → Fin (h+r)) ∘
      Prod.map (moveSlots e (Equiv.refl _)) id = Prod.map (moveSlots e τ) id := by
    funext ⟨x,j⟩
    rcases x with i|i|i <;> rfl
  rw [he]

end HTProof.Pairing.Defect.Intrinsic.Transfer
end
