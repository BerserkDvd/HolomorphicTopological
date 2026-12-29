module

public import HTProof.Fields.DefectJoined
public import HTProof.Universal.IntrinsicCutOperator

/-!
# The operator of a contracted set of vertices and its sign

Layer F, for statement D8 of `SPEC.md`, section 7. In the anomaly of a graph `B` a set `C` of
vertices contributes by the operator `Graph.Defect.Intrinsic.cutOperator`. This is the weight of
`B[C]`, as a polynomial in the derivatives at the vertices in `C` and in the shifts of the other
edges, times a sign. `D` is the set of the vertices on the defect and `E` the set of the defect
edges.

* `localOperator` is the operator without this sign.
* `tight_active`: if `C` is not empty, `B` and `B[C]` are connected and `τ(B[C]) = 0`, then `C`
  contains an edge. The condition `active C B` says that `B` and `B[C]` are connected and that `C`
  contains an edge.
* `split_operator`: for a connected graph `B` the operator `cutOperator` is the sign
  `insertionOrientation` times `localOperator` if `active C B` holds and `τ(B[C]) = 0`. For all
  other sets `C` it is zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Graph.Defect.Intrinsic MvPolynomial
open scoped Classical
variable {n m h t r s k : ℕ} (D C : Finset (Fin (n+1))) (B : Graph (n+1) m) (E : Finset (Fin m))
  (q : Fin k → Fin m × Fin (h+r)) (he : E ⊆ B.edgeSet D) (hc : 0 < r+s)

/-- The weight of the graph `B[C]` as an operator on the contracted graph, without the sign of the
insertion. It is a polynomial in the derivatives at the vertices and in the shifts of the edges
outside `C`, and the momentum of a vertex in `C` is replaced by `momentumOperator`. If `C` meets the
defect, it is given by the weight `markedPoly`, divided by `vertexFactor h = π^(-h)`. If `C` lies in
the bulk, it is the weight `insertionPoly` of the bulk theory times `(-1)^(d (|C|-1))`, where `d` is
the dimension of the bulk, and zero if `B[C]` is not a Laman graph. It is zero if `B[C]` is not
connected. The word `q` lists the holomorphic derivatives of the edges. -/
def localOperator (t : ℕ) (he : E ⊆ B.edgeSet D) (hc : 0 < r+s) :
    MvPolynomial (B.InsertionVar C (h+r)) ℂ :=
  if hg : (B.induced C).Connected then
    if hd : (Graph.Defect.innerMarks D C).Nonempty then
      (Graph.Defect.vertexFactor h)⁻¹ •
        aeval (B.momentumOperator C) (markedPoly (Graph.Defect.innerMarks D C)
          (B.induced C) (innerSpecies B E C) (B.innerWord C q) t hg hd (inner_allowed D B E C he) hc)
    else if (B.induced C).Laman (h+r) (t+s) then
      (-1 : ℂ)^((h+r+(t+s))*(C.card-1)) • B.insertionPoly C (t+s) q
    else 0
  else 0

/-- A nonempty set `C` of vertices with a connected graph `B[C]` and `τ(B[C]) = 0` contains an
edge. -/
theorem tight_active (hg : B.Connected) (hi : (B.induced C).Connected) (hn : C.Nonempty)
    (ht : Graph.Defect.Intrinsic.tau D B E C h t r s = 0) : active C B := by
  refine ⟨hg,?_,hi⟩
  by_contra hz
  have ha := edge_bound _ hi
  have h0 := Finset.not_nonempty_iff_eq_empty.mp hz
  have h1 := Finset.card_pos.mpr hn
  rw [h0,Finset.card_empty] at ha
  have hi' : (C ∩ D).card ≤ C.card := Finset.card_le_card Finset.inter_subset_left
  have h2 : (C ∩ D).card - 1 = 0 := by omega
  simp [Graph.Defect.Intrinsic.tau,Graph.Defect.tau,Graph.tau,Graph.Defect.loss,
    ← edgeSet_card,h0,h2,show C.card = 1 by omega] at ht

/-- The operator of the set `C` is the sign of the insertion times `localOperator`. It is zero
unless `C` contains an edge, `B[C]` is connected and `τ(B[C]) = 0`. -/
theorem split_operator (hg : B.Connected) :
    cutOperator D B E C q t he hc =
      if active C B ∧ Graph.Defect.Intrinsic.tau D B E C h t r s = 0 then
        insertionOrientation D B E C h t r s • localOperator D C B E q t he hc
      else 0 := by
  unfold cutOperator
  split
  · rename_i hp
    rw [ite_eq_left (And.intro (tight_active D C B E hg hp.2.2 hp.2.1 hp.1) hp.1),
      localOperator,dite_eq_left hp.2.2]
    split
    · rw [smul_smul]
    split
    · rw [smul_smul]
    · rw [smul_zero]
  rename_i hp
  symm
  apply ite_eq_right
  rintro ⟨⟨_,⟨e,he⟩,hi⟩,ht⟩
  exact hp ⟨ht,⟨_,((B.mem_edgeSet C e).mp he).1⟩,hi⟩

end HTProof.Pairing.Defect.Intrinsic
end
