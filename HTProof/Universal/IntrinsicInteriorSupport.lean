module

public import HTProof.Universal.IntrinsicExteriorSupport

/-!
# Power counting on all three kinds of inner graph

Section 7, U8(d). On an unmarked cluster use the bulk Laman
condition, and on a wholly confined cluster the intrinsic one.
Both imply the same two-species support test as a mixed cluster.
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

theorem bulk_supported (hg : G.Laman (h+r) (t+s)) :
    Supported ∅ G ∅ h t r s := by
  refine ⟨by ext; simp [Graph.mem_edgeList],fun S hs => ?_⟩
  simpa [tau,Graph.Defect.tau,Graph.Defect.loss] using hg.2 S (size_of_edge G S hs)

theorem intrinsic_tau (hs : 0 < C.card) :
    tau Finset.univ G Finset.univ C h t r s = G.tau h t C := by
  rw [tau,Graph.Defect.tau,Graph.Defect.loss,Finset.inter_univ,Finset.inter_univ,edgeSet_card]
  unfold Graph.tau
  zify [hs]
  ring

theorem plane_supported (hg : G.Laman h t) :
    Supported Finset.univ G Finset.univ h t r s := by
  refine ⟨by ext; simp [Graph.mem_edgeList],fun S hs => ?_⟩
  have hh := size_of_edge G S hs
  rw [intrinsic_tau G S (by omega)]
  exact hg.2 S hh

variable (q : List (Fin m × Fin (h+r)))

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
