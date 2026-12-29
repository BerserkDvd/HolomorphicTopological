module

public import HTProof.Universal.DefectCornerPair
public import HTProof.Universal.GraphLoops

/-!
# The quadratic identity at a positive scale

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). Let `Γ` be a connected graph with
a vertex on the defect and `a` a test form. The sum of the upper faces of `Γ` at the scale `L` for
the differential `𝐝 a` is a sum over sets `C` of vertices. In the term of `C` the polynomial of the
induced graph `Γ[C]` acts on the upper faces of the contracted graph `Γ(C)` (`Diagram.paired`). The
sum runs over the proper sets `C` for which `Γ[C]` is connected, has an edge, and satisfies
`τ(Γ[C]) = 0` (`corner_identity`), or over all proper sets, since the others contribute zero
(`surface_cuts`).

The proof adds up Stokes' theorem on the upper faces of all edges. The quadratic identities of U7
are obtained from this identity for `L → 0`, in `Fields/DefectJacobiGraph.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Diagram
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ} (d : Diagram h t r s) (hc : 0 < r+s) {L : ℝ}

/-- **The quadratic identity at the scale `L`**: the upper faces of the graph for `𝐝 a` are the sum
over the sets `C` in `innerCuts` of the terms `paired`. -/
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

/-- For a proper set `C` of vertices which is not in `innerCuts` the polynomial `cutOperator` is
zero. -/
theorem inactive {C : Finset (Fin d.n)} (hp : C ≠ Finset.univ) (ha : C ∉ d.innerCuts) :
    cutOperator d.D d.G C d.q t hc = 0 := by
  apply dite_eq_right
  rintro ⟨ht,hn,hg⟩
  refine ha (Finset.mem_filter.mpr ⟨d.mem_cuts.mpr ⟨hp,hg⟩,?_,ht⟩)
  by_contra hn'
  have hz := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn')
  have he := Pairing.edge_bound _ hg
  have h1 : C.card = 1 := by have := Finset.card_pos.mpr hn; omega
  rw [d.G.edgeSet_card C] at hz
  rw [tau,Graph.tau,h1,hz] at ht
  push_cast at ht
  have hx := Int.natCast_nonneg (loss d.D C r s)
  linarith

/-- **The quadratic identity as a sum over all proper sets of vertices.** -/
theorem surface_cuts (hL : 0 < L) :
    surface d.D d.G d.q (Form.d (posFrame _ _ _) d.a) L =
      ∑ C ∈ Finset.univ.erase (Finset.univ : Finset (Fin d.n)), d.paired hc C L := by
  rw [d.corner_identity hc hL]
  refine Finset.sum_subset (Finset.Subset.trans (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)) fun C hC hn => ?_
  rw [paired,d.inactive hc (Finset.mem_erase.mp hC).1 hn,map_zero,mul_zero]

end HTProof.Graph.Defect.Diagram
end
