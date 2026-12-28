module

public import HTProof.Universal.DefectCornerPair

/-!
# Mixed Stokes for nested surfaces

Section 7, U7. The signed sum of the inner operators acting on exterior
upper faces is the surface of the differential. Both edge orderings
are inherited from the original graph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Diagram
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ} (d : Diagram h t r s) (hc : 0 < r+s) {L : ℝ}

theorem corner_identity (hL : 0 < L) :
    surface d.D d.G d.q (Form.d (posFrame _ _ _) d.a) L =
      ∑ C ∈ d.innerCuts, d.paired hc C L := by
  have he (i) : (d.markTime hL i).active =
      d.innerCuts.filter (fun C => i ∈ (d.G.edgeSet C)ᶜ) := by
    rw [innerCuts,Finset.filter_filter]
    change d.cuts.filter (fun C => i ∉ d.G.edgeSet C ∧
      (d.G.edgeSet C).Nonempty ∧ tau d.D d.G C h t r s = 0) = _
    apply Finset.filter_congr
    intro C _
    simp only [Finset.mem_compl]
    tauto
  have hh := d.boundary_sum hL
  simp only [Corner.boundary_density _ hc,he] at hh
  change (∑ i, ∑ C ∈ d.innerCuts.filter (fun C => i ∈ (d.G.edgeSet C)ᶜ),
    ∫ τ in BoxTrace.cube _ L, (d.markTime hL i).density hc C τ) = _ at hh
  simp only [Finset.sum_filter] at hh
  rw [Finset.sum_comm] at hh
  apply mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hL.ne'))
  rw [neg_mul,← hh,Finset.mul_sum]
  refine Finset.sum_congr rfl fun C ha => ?_
  rw [← d.pair_sum hc hL C ha]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

private theorem edge_count {n m : ℕ} (G : Graph n m) (hg : G.Connected) : n ≤ m+1 := by
  cases n with
  | zero => omega
  | succ n =>
    have h := Finset.card_le_univ G.tree
    rw [G.card_tree hg,Fintype.card_fin] at h
    omega

theorem inactive {C : Finset (Fin d.n)} (hp : C ≠ Finset.univ) (ha : C ∉ d.innerCuts) :
    cutOperator d.D d.G C d.q t hc = 0 := by
  apply dite_eq_right
  rintro ⟨ht,hn,hg⟩
  refine ha (Finset.mem_filter.mpr ⟨d.mem_cuts.mpr ⟨hp,hg⟩,?_,ht⟩)
  by_contra hn'
  have hz := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn')
  have he := edge_count _ hg
  have h1 : C.card = 1 := by have := Finset.card_pos.mpr hn; omega
  rw [d.G.edgeSet_card C] at hz
  rw [tau,Graph.tau,h1,hz] at ht
  push_cast at ht
  have hx := Int.natCast_nonneg (loss d.D C r s)
  linarith

theorem surface_cuts (hL : 0 < L) :
    surface d.D d.G d.q (Form.d (posFrame _ _ _) d.a) L =
      ∑ C ∈ Finset.univ.erase (Finset.univ : Finset (Fin d.n)), d.paired hc C L := by
  rw [d.corner_identity hc hL]
  refine Finset.sum_subset (Finset.Subset.trans (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)) fun C hC hn => ?_
  rw [paired,d.inactive hc (Finset.mem_erase.mp hC).1 hn,map_zero,mul_zero]

end HTProof.Graph.Defect.Diagram
end
