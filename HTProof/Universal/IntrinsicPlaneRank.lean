module

public import HTProof.Universal.IntrinsicTest

/-!
# Removing the tangent translation mode

Section 7, U6. The tree of a graph with an isolated root uses only
edges of the original greedy tree. This transports the simultaneous
prefix inequalities to the projective integral.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)

private def complete (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun x := Fin.lastCases (motive := fun _ => ℝ) (-∑ v, x v) x
  map_add' x y := by funext i; cases i using Fin.lastCases <;> simp [Finset.sum_add_distrib,add_comm]
  map_smul' c x := by funext i; cases i using Fin.lastCases <;> simp [Finset.mul_sum]

theorem lift_tree (A : Graph (n+1) m) : A.lift.tree ⊆ A.tree := by
  have hx : A.lift.incVec = complete n ∘ A.incVec := by
    funext e i
    cases i using Fin.lastCases with
    | cast j => simp [complete,incVec,incidence,lift]
    | last =>
      have hh := A.incidenceLast_add_sum e
      rw [eq_neg_iff_add_eq_zero.symm] at hh
      simpa [complete,incVec,incidenceLast,incidence,lift] using hh
  intro e he
  rw [tree,hx,mem_greedy] at he
  rw [tree,mem_greedy]
  intro ha
  apply he
  rw [Set.image_comp,← Submodule.map_span]
  exact ⟨_,ha,rfl⟩

theorem plane_rank {G : Graph (n+1) (m+1)} {b p d c : ℕ} {B : Graph (p+1) b}
    {j : Fin b ↪ Fin (m+1)} (hr : Rank G.lift B j d c) : Rank G B j d c := by
  intro σ τ N K hn hm hk hf
  have hl : rk (G.lift.permEdges σ) N ≤ rk (G.permEdges σ) N :=
    Finset.card_le_card (Finset.filter_subset_filter _ (lift_tree (G.permEdges σ)))
  exact (hr σ τ N K hn hm hk hf).trans (by gcongr)

end HTProof.Graph.Defect.Intrinsic
end
