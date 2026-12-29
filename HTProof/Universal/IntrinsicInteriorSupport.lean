module

public import HTProof.Universal.IntrinsicExteriorSupport

/-!
# Counting conditions for graphs in the bulk, on the defect, and with both

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`
and the defect is `ℂ^h × ℝ^t`.

The conditions `Supported` say that the defect edges are all edges between vertices on the defect,
and that `τ(Γ[S]) ≥ 0` for all `S` such that `Γ[S]` has an edge. They are proved here for the three
kinds of subgraphs which can contribute to the limit of the lower faces:

* `bulk_supported`: a Laman graph without vertices on the defect;
* `plane_supported`: a graph with all vertices and edges on the defect, which is Laman for the
  dimension of the defect. Its exponent `τ` is that of section 3.1 of `SPEC.md` for this dimension
  (`intrinsic_tau`);
* `marked_support`: a connected graph with a vertex on the defect whose polynomial `markedPoly` in
  the momenta is not zero. The codimension of the defect is positive.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory BoxTrace MvPolynomial
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (C : Finset (Fin n)) (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (L : ℝ)

private theorem size_of_edge (he : 0 < (G.edgeList C).length) : 2 ≤ C.card := by
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos he
  have hh := (G.mem_edgeList C e).mp he
  exact Finset.one_lt_card.mpr ⟨_,hh.1,_,hh.2,G.src_ne_tgt e⟩

/-- A Laman graph in the bulk, without vertices on the defect, satisfies the counting conditions
`Supported`. -/
theorem bulk_supported (hg : G.Laman (h+r) (t+s)) :
    Supported ∅ G ∅ h t r s := by
  refine ⟨by ext; simp [Graph.mem_edgeList],fun S hs => ?_⟩
  simpa [tau,Graph.Defect.tau,Graph.Defect.loss] using hg.2 S (size_of_edge G S hs)

/-- If all vertices and edges are on the defect, the exponent `τ` of a nonempty set of vertices is
that of a graph without a defect in `ℂ^h × ℝ^t`. -/
theorem intrinsic_tau (hs : 0 < C.card) :
    tau Finset.univ G Finset.univ C h t r s = G.tau h t C := by
  rw [tau,Graph.Defect.tau,Graph.Defect.loss,Finset.inter_univ,Finset.inter_univ,edgeSet_card]
  unfold Graph.tau
  zify [hs]
  ring

/-- A graph with all vertices and edges on the defect which is Laman for the dimension of the defect
satisfies the counting conditions `Supported`. -/
theorem plane_supported (hg : G.Laman h t) :
    Supported Finset.univ G Finset.univ h t r s := by
  refine ⟨by ext; simp [Graph.mem_edgeList],fun S hs => ?_⟩
  have hh := size_of_edge G S hs
  rw [intrinsic_tau G S (by omega)]
  exact hg.2 S hh

variable (q : List (Fin m × Fin (h+r)))

/-- If the polynomial `markedPoly` of a connected graph with a vertex on the defect is not zero, the
graph satisfies the counting conditions `Supported`. -/
theorem marked_support (hg : G.Connected) (hd : D.Nonempty)
    (had : E ⊆ G.edgeSet D) (hc : 0 < r+s)
    (hn : markedPoly D G E q t hg hd had hc ≠ 0) :
    Supported D G E h t r s := by
  unfold markedPoly at hn
  split at hn
  · by_cases hl : Laman D G E h t r s
    · exact hl.2
    exact (hn (poly_zero _ _ _ _ _ _ _ _ _ hl)).elim
  rename_i hu
  have hx : D = Finset.univ := by simpa [Finset.nonempty_iff_ne_empty] using hu
  unfold purePoly at hn
  split at hn
  · rename_i he
    rw [hx,he.1]
    apply plane_supported
    by_contra hh
    simp [planePoly,bulkPoly,hh] at hn
  · contradiction

end HTProof.Graph.Defect.Intrinsic
end
