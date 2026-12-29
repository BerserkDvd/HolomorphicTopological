module

public import HTProof.Universal.IntrinsicRank

/-!
# The rank inequalities with the last vertex at the origin

Layer U, for statement U6 of `SPEC.md` with a defect (section 7).

If the integrand contains a test form, one integrates over the positions of all vertices. This is
described by the graph `G.lift` with a further vertex, which has no edges and is at the origin. In
the plane-wave integral the last vertex of `G` itself is at the origin. The edges of the greedy tree
of `G.lift` belong to the greedy tree of `G` (`lift_tree`). Therefore the inequality `Rank` for
`G.lift` implies the one for `G` (`plane_rank`). For `G.lift` it holds if the product of the
propagators is not identically zero (`rank`).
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

/-- The edges of the greedy tree of the graph with a further isolated vertex belong to the greedy
tree of the graph. -/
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

/-- The inequality `Rank` for the graph with a further isolated vertex implies the inequality for
the graph itself, with the same normal graph `B`. -/
theorem plane_rank {G : Graph (n+1) (m+1)} {b p d c : ℕ} {B : Graph (p+1) b}
    {j : Fin b ↪ Fin (m+1)} (hr : Rank G.lift B j d c) : Rank G B j d c := by
  intro σ τ N K hn hm hk hf
  have hl : rk (G.lift.permEdges σ) N ≤ rk (G.permEdges σ) N :=
    Finset.card_le_card (Finset.filter_subset_filter _ (lift_tree (G.permEdges σ)))
  exact (hr σ τ N K hn hm hk hf).trans (by gcongr)

end HTProof.Graph.Defect.Intrinsic
end
