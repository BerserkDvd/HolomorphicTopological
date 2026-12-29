module

public import HTProof.Fields.TaylorCuts

/-!
# A double sum, sorted by the total length of the tuples

Layer A of `SPEC.md` by content: no graph and no field appears here. It is used for statement D3.
Let `F i j` be zero for `i = 0`, for `j < 2` and for `i + j ≥ b`. Its sum over all `i` and `j` is
sorted by `i + j` (`regroup`). For the sums over tuples in `TaylorCuts.lean` the result is a sum
over the tuples of each length and the subsets of their positions (`regroup_cuts`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Taylor

open scoped Classical

variable {β M : Type} [Fintype β] [AddCommGroup M] [Module ℂ M]

omit [Module ℂ M] in
/-- The double sum, sorted by `i + j`. -/
theorem regroup (F : ℕ → ℕ → M) (b : ℕ)
    (hz : ∀ i j, i = 0 ∨ j < 2 ∨ b ≤ i+j → F i j = 0) :
    ∑ i ∈ Finset.range (b-3), ∑ j ∈ Finset.range (b-2), F (i+1) (j+2) =
      ∑ k ∈ Finset.range (b-3), ∑ j ∈ Finset.range (k+3+1), F (k+3-j) j := by
  let A := Finset.range (b-3) ×ˢ Finset.range (b-2)
  let B := (Finset.range (b-3)).sigma fun k => Finset.range (k+3+1)
  have ha : ∑ p ∈ A, F (p.1+1) (p.2+2) =
      ∑ p ∈ A with p.1+p.2+3 < b, F (p.1+1) (p.2+2) := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn =>
      hz _ _ (Or.inr (Or.inr (by
        have h : ¬ p.1+p.2+3 < b := fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩)
        omega)))
  have hb : ∑ p ∈ B, F (p.1+3-p.2) p.2 =
      ∑ p ∈ B with 2 ≤ p.2 ∧ p.2 < p.1+3, F (p.1+3-p.2) p.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => hz _ _ ?_
    have h : ¬ (2 ≤ p.2 ∧ p.2 < p.1+3) := fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩)
    omega
  rw [← Finset.sum_product _ _ (fun p => F (p.1+1) (p.2+2)),
    ← Finset.sum_sigma _ _ (fun p : ((_:ℕ) × ℕ) => F (p.1+3-p.2) p.2),ha,hb]
  refine Finset.sum_bij' (fun p _ => ⟨p.1+p.2,p.2+2⟩)
    (fun p _ => (p.1+2-p.2,p.2-2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    simp only [A,B,Finset.mem_filter,Finset.mem_product,Finset.mem_sigma,Finset.mem_range] at *
    omega
  · rintro ⟨k,j⟩ hp
    simp only [A,B,Finset.mem_filter,Finset.mem_product,Finset.mem_sigma,Finset.mem_range] at *
    omega
  · rintro ⟨i,j⟩ _
    change (i+j+2-(j+2),j+2-2) = (i,j)
    congr 1
    omega
  · rintro ⟨k,j⟩ hp
    simp only [Finset.mem_filter] at hp
    change Sigma.mk (β := fun _ : ℕ => ℕ) (k+2-j+(j-2)) (j-2+2) = ⟨k,j⟩
    rw [show k+2-j+(j-2) = k by omega,show j-2+2 = j by omega]
  · rintro ⟨i,j⟩ _
    change F (i+1) (j+2) = F (i+j+3-(j+2)) (j+2)
    rw [show i+j+3-(j+2) = i+1 by omega]

/-- The same for sums over pairs of tuples. -/
theorem regroup_cuts (K : Family β M) (b : ℕ)
    (hz : ∀ i j e g, i = 0 ∨ j < 2 ∨ b ≤ i+j → K i j e g = 0) :
    ∑ i ∈ Finset.range (b-3), ∑ j ∈ Finset.range (b-2), weight K (i+1) (j+2) =
      ∑ k ∈ Finset.range (b-3), (Nat.factorial (k+3) : ℂ)⁻¹ •
        ∑ e : Fin (k+3) → β, ∑ B, cutValue K e B := by
  have h (i j : ℕ) (hh : i = 0 ∨ j < 2 ∨ b ≤ i+j) : weight K i j = 0 := by
    simp [weight,total,fun e g => hz i j e g hh]
  rw [regroup _ _ h]
  exact Finset.sum_congr rfl fun k _ => diagonal_sum_eq K (k+3)

end HTProof.Pairing.Taylor
end
