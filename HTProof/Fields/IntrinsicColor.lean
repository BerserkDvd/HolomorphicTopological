module

public import HTProof.Fields.GradedInputs
public import HTProof.Fields.PairingData

/-!
# The bulk edges and the defect edges of a matching

Layer F, for statement D8 of `SPEC.md`, section 7. A matching joins letters at different vertices in
pairs, and its graph has one edge for each pair. The fields of the bulk have the labels `.inl i` and
the fields of the defect the labels `.inr i`. `D` is the set of the vertices on the defect.

* `intrinsicEdge`: a pair is a defect edge if it joins two fields of the defect at vertices on the
  defect. All other pairs are bulk edges.
* `colors D w a p` is the set of the defect edges of the matching `p`. In the names of this and of
  other files the colour or the species of an edge says whether it is a bulk edge or a defect edge.
* `pair` is the scalar of a pair: the pairing of `G` for two fields of the bulk, the pairing of `A`
  for a defect edge, and zero in all other cases.
* `pair_parity`, `edge_parity`: if the scalars are not zero, the number of odd letters in a pair has
  the parity of the degree of its propagator. This is `d-1` for a bulk edge and `p-1` for a defect
  edge, for the dimensions `d = h+r+(t+s)` of the bulk and `p = h+t` of the defect.

Two fields of the bulk at vertices on the defect can be paired here. The form of a graph with such
an edge vanishes (`Graph.Defect.Intrinsic.selection`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct Koszul
open scoped Classical
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (D : Finset (Fin (n+1))) (w : Fin k → Fin (n+1)) (a : Fin k → ι ⊕ κ)

/-- The pair `e` of letters is a defect edge: both letters are fields of the defect, and their
vertices are on the defect. `w` gives the vertices of the letters and `a` their labels. -/
def intrinsicEdge (e : Edge k) : Prop :=
  internal w D e ∧ (a (ofLex e).1).isRight ∧ (a (ofLex e).2).isRight

/-- The set of the defect edges of a matching. The other edges are bulk edges. -/
def colors (p : Matching w) : Finset (Fin p.val.card) :=
  Finset.univ.filter fun i => intrinsicEdge D w a (label p i)

/-- The defect edges join two vertices on the defect. -/
theorem allowed (p : Matching w) : colors D w a p ⊆ (graph p).edgeSet D := by
  intro i hi
  exact (label_internal D p i).mp (Finset.mem_filter.mp hi).2.1

/-- The scalar of a pair of letters: the pairing of `G` for two fields of the bulk, the pairing of
`A` for two fields of the defect at vertices on the defect, and zero otherwise. -/
def pair (e : Edge k) : ℂ :=
  if (ofLex e).1 = (ofLex e).2 then 0 else
  match a (ofLex e).1, a (ofLex e).2 with
  | .inl i, .inl j => G.pair i j
  | .inr i, .inr j => if internal w D e then A.pair i j else 0
  | _, _ => 0

/-- The number of odd letters in a pair with nonzero scalar has the parity of the degree of the
propagator, which is `h+t-1` for a defect edge and `h+r+(t+s)-1` for a bulk edge. -/
theorem pair_parity (e : Edge k) (hne : pair G A D w a e ≠ 0) :
    (-1 : ℂ)^((oddPlaces (Sum.elim G.odd A.odd) a ∩ ends e).card) =
      (-1 : ℂ)^((if intrinsicEdge D w a e then h+t else h+r+(t+s))-1) := by
  unfold pair at hne
  split at hne
  · contradiction
  rename_i hd
  let o := Sum.elim G.odd A.odd
  have hc : (oddPlaces o a ∩ ends e).card =
      (o (a (ofLex e).1)).toNat + (o (a (ofLex e).2)).toNat := by
    rw [Finset.inter_comm, ends, Finset.inter_insert, Finset.singleton_inter]
    cases hi : o (a (ofLex e).1) <;> cases hj : o (a (ofLex e).2) <;>
      simp [oddPlaces,hi,hj,hd]
  rw [hc,intrinsicEdge]
  cases hi : a (ofLex e).1 <;> cases hj : a (ofLex e).2 <;>
    simp [hi,hj,o] at hne ⊢
  · exact G.parity _ _ hne
  · by_cases hp : internal w D e
    · rw [ite_eq_left hp]
      exact A.parity _ _ (by simpa [hp] using hne)
    · simp [hp] at hne

/-- If the Wick factor of a matching is not zero, the number of odd letters in each of its pairs has
the parity of the degree of the propagator of this pair. -/
theorem edge_parity (p : Matching w)
    (hn : wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p ≠ 0)
    (i : Fin p.val.card) :
    (-1 : ℂ)^((oddPlaces (Sum.elim G.odd A.odd) a ∩ ends (label p i)).card) =
      (-1 : ℂ)^((if i ∈ colors D w a p then h+t else h+r+(t+s))-1) := by
  simp only [colors,Finset.mem_filter,Finset.mem_univ,true_and]
  exact pair_parity G A D w a _ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn)
    (label p i) (label_mem p i))

end HTProof.Pairing.Defect.Intrinsic
end
