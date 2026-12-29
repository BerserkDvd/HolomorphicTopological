module

public import HTProof.Universal.DefectCornerCancel
public import HTProof.Universal.DefectCornerSlice

/-!
# The contribution of a subgraph on all upper faces

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). Let `C` be a proper set of
vertices of the graph `Γ`, such that `Γ[C]` is connected, has an edge, and satisfies `τ(Γ[C]) = 0`
(`Diagram.innerCuts`). It contributes on every upper face `{t_i = L}` for an edge `i` outside
`Γ[C]`. The sum of these contributions is `-L` times `Diagram.paired`: the polynomial `cutOperator`
of `Γ[C]` acts on the sum of the upper faces of the contracted graph `Γ(C)`, with a sign
(`Diagram.pair_sum`).

`Corner.boundary_density` is the formula of `DefectCornerSum.lean` for one face with these
contributions inserted.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {h t r s : ℕ} {L : ℝ}

/-- The integral over the cube of times does not change if the times are numbered in another way. -/
theorem index_cube {p : ℕ} {I : Type} [Fintype I] (σ : Fin p ≃ I)
    (L : ℝ) (g : (Fin p → ℝ) → ℂ) :
    IntegrableOn g (cube p L) →
      IntegrableOn (fun u => g (u ∘ σ)) (BoxTrace.cube I L) ∧
      (∫ u in BoxTrace.cube I L, g (u ∘ σ)) = ∫ t' in cube p L, g t' :=
  fun hi => ⟨(BoxTrace.region_reindex σ 0 L g).1 hi,(BoxTrace.region_reindex σ 0 L g).2⟩

namespace Corner
variable (d : Corner h t r s) (hc : 0 < r+s) {C : Finset (Fin d.n)}

/-- The contribution of `C` on the face `{t_ω = L}` is integrable. Its integral can be taken over
the times of the edges of the contracted graph in their order. -/
theorem clock (ha : C ∈ d.active) (j : Fin (d.G.edgeSet C)ᶜ.card)
    (he : (d.G.outerEdge C j).val = d.ω) :
    IntegrableOn (d.density hc C) (BoxTrace.cube _ d.L) ∧
    (∫ τ in BoxTrace.cube _ d.L, d.density hc C τ) =
      ∫ τ in cube (d.G.edgeSet C)ᶜ.card d.L,
        Rim.side d.D d.G C d.q d.a d.L (cutOperator d.D d.G C d.q t hc) j τ := by
  obtain ⟨_,ho,hne,_⟩ := d.mem_active.mp ha
  have hn : C.Nonempty := by
    obtain ⟨e,he⟩ := hne
    exact ⟨_,((d.G.mem_edgeSet C e).mp he).1⟩
  have hh : (d.G.outerEdge C).symm ⟨d.ω,Finset.mem_compl.mpr ho⟩ = j :=
    (d.G.outerEdge C).symm_apply_eq.mpr (Subtype.ext he.symm)
  rw [density,dite_eq_left (Finset.mem_compl.mpr ho),hh]
  exact index_cube (d.G.outerEdge C).toEquiv d.L _
    ((Rim.side_integral d.D d.G C d.q d.a d.connected d.marked hc hn d.test d.pos _).1 j)

/-- **The boundary term of an upper face** is the sum of the integrals of `density` over the sets in
`active`. -/
theorem boundary_density :
    d.boundary = ∑ C ∈ d.active, ∫ τ in BoxTrace.cube _ d.L, d.density hc C τ := by
  refine d.boundary_eq hc (d.density hc) ?_ (d.slices hc)
  intro C ha
  let i : ↥(d.G.edgeSet C)ᶜ := ⟨d.ω,Finset.mem_compl.mpr (d.mem_active.mp ha).2.1⟩
  exact (d.clock hc ha ((d.G.outerEdge C).symm i)
    (congrArg Subtype.val ((d.G.outerEdge C).apply_symm_apply i))).1

end Corner

namespace Diagram
variable (d : Diagram h t r s) (hc : 0 < r+s)

/-- The proper sets `C` of vertices with connected `Γ[C]`, such that `Γ[C]` has an edge and
`τ(Γ[C]) = 0`. -/
def innerCuts := d.cuts.filter fun C =>
  (d.G.edgeSet C).Nonempty ∧ tau d.D d.G C h t r s = 0

/-- The polynomial `cutOperator` of `Γ[C]` acting on the sum of the integrals over the upper faces
of the contracted graph at the scale `L`, with a sign. -/
def paired (hc : 0 < r+s) (C : Finset (Fin d.n)) (L : ℝ) :=
  (-1 : ℂ)^Rim.degree d.D C h t r s * Rim.contracted d.D d.G C d.q d.a L
    (cutOperator d.D d.G C d.q t hc)

/-- **The sum of the contributions of `C` on all upper faces** is `-L` times `paired`. -/
theorem pair_sum (hL : 0 < L) (C : Finset (Fin d.n)) (ha : C ∈ d.innerCuts) :
    (∑ i ∈ (d.G.edgeSet C)ᶜ,
       ∫ τ in BoxTrace.cube _ L, (d.markTime hL i).density hc C τ) =
      -(L : ℂ) * d.paired hc C L := by
  obtain ⟨hb,he,ht⟩ := Finset.mem_filter.mp ha
  obtain ⟨e,he'⟩ := he
  have hn : C.Nonempty := ⟨_,((d.G.mem_edgeSet C e).mp he').1⟩
  refine Eq.trans ?_ (Rim.side_integral d.D d.G C d.q d.a d.connected d.marked hc hn
    d.test hL (cutOperator d.D d.G C d.q t hc)).2
  symm
  refine Finset.sum_bij (fun j _ => (d.G.outerEdge C j).val)
    (fun j _ => (d.G.outerEdge C j).prop) (fun _ _ _ _ h =>
      (d.G.outerEdge C).injective (Subtype.ext h)) ?_ ?_
  · intro i hi
    obtain ⟨j,hj⟩ := (d.G.outerEdge C).surjective ⟨i,hi⟩
    exact ⟨j,Finset.mem_univ _,congrArg Subtype.val hj⟩
  · intro j _
    let k := d.markTime hL (d.G.outerEdge C j).val
    have hk : C ∈ k.active := k.mem_active.mpr
      ⟨hb,Finset.mem_compl.mp (d.G.outerEdge C j).prop,⟨e,he'⟩,ht⟩
    exact (k.clock hc hk j rfl).2.symm

end Diagram

end HTProof.Graph.Defect
end
