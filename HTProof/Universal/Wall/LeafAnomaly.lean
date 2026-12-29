module

public import HTProof.Universal.Wall.LeafTheorems

/-!
# The anomaly of a graph with a leaf

Layer U, for statement D13 of `SPEC.md`. A graph gets a leaf at the vertex `v`: one more vertex on
the wall, which is the first one, and an edge from it to `v`, the first edge. The anomaly of the
graph with the leaf, in the order of Wick's theorem, is the anomaly of the old graph with one more
function `jump L` of the height of `v` in the test form (`leaf_anomaly_core`). In the term with the
differential the function `jump` is differentiated, but not its jump at the wall: the upper face of
the new edge gives the one-form `jumpSlope L u du` (`leaf_faces`).

The propagator of the new edge is a form of degree `h+t`, and it stands in front of the others. So
the signs of the faces of the old edges and of the term with the differential get the factor
`(-1)^(h+t)` (`sign_face`, `sign_all`), which cancels the one of the leaf.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann MeasureTheory WallLeaf
open scoped Classical

variable {n m k h t : ℕ} {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)}
  {u : Fin k → Fin m × Fin (h+0)} {L : ℝ}

/-! ### The signs of the faces -/

section Signs

theorem edgeDegree_leaf (e : Fin m) :
    edgeDegree (leafEdges E) h t 0 1 e.succ = edgeDegree E h t 0 1 e := by
  unfold edgeDegree
  exact if_congr (mem_leafEdges E e) rfl rfl

theorem edgeDegree_new : edgeDegree (leafEdges E) h t 0 1 0 = h+t+1 := by
  rw [edgeDegree, ite_eq_right (zero_notMem_leafEdges E)]
  omega

/-- The propagator of the new edge has the degree `h+t`. -/
theorem sign_new (i : ℕ) : (-1 : ℂ) ^ (h+t+1+1+i) = leafSign h t * (-1) ^ i := by
  rw [leafSign, pow_add, pow_add _ (h+t+1), pow_add _ (h+t), pow_one]
  ring

theorem sign_all : (-1 : ℂ) ^ (∑ j, reduced (edgeDegree (leafEdges E) h t 0 1) j) =
    leafSign h t * (-1) ^ (∑ j, reduced (edgeDegree E h t 0 1) j) := by
  simp only [Fin.sum_univ_succ, reduced, edgeDegree_leaf, edgeDegree_new, sign_new]

theorem sign_face (e : Fin m) :
    (-1 : ℂ) ^ (∑ j ∈ Finset.Iio e.succ, reduced (edgeDegree (leafEdges E) h t 0 1) j) =
      leafSign h t * (-1) ^ (∑ j ∈ Finset.Iio e, reduced (edgeDegree E h t 0 1) j) := by
  rw [← sign_new, ← Finset.filter_gt_eq_Iio, Finset.sum_filter, ← Finset.filter_gt_eq_Iio,
    Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.succ_pos, ite_true, Fin.succ_lt_succ_iff, reduced, edgeDegree_leaf, edgeDegree_new]

end Signs

/-! ### The theorem -/

variable (hL : 0 < L) (hg : G.Connected) (hE : E ⊆ G.edgeSet D) (hu : Dᶜ.Nonempty) (v : Fin n)
  (l : List (Fin (h+0))) {a : TestForm n (h+0) (t+1)} (ha : IsTestData a) (κ : ℕ → ℕ)
include hL hg hE hu ha

/-- The upper faces of a graph with a leaf. The new edge gives the term with the one-form
`jumpSlope L u du`. -/
theorem leaf_faces : wickFaces (leafMarks D) (G.withLeaf v) (leafEdges E) (leafWords l u)
      (leafForm (jumpMap L κ n a)) L = (if l = [] then 1 else 0) *
    ((-1) ^ (∑ e, reduced (edgeDegree E h t 0 1) e) *
        (∫ x in cube m L, fixedValue D G E u (slopeAt L v (jumpMap L κ n a)) x) +
      wickFaces D G E u (jumpAt L v (jumpMap L κ n a)) L) := by
  rw [wickFaces, Fin.sum_univ_succ, show Finset.Iio (0 : Fin (m+1)) = ∅ from Finset.Iio_bot,
    Finset.sum_empty, pow_zero, one_mul, setIntegral_congr_fun (measurableSet_cube m L)
      fun x hx => fixedFace_new hL hx, integral_const_mul, integral_const_mul, mul_add]
  refine congrArg₂ (· + ·) rfl ?_
  cases m with
  | zero => simp [wickFaces]
  | succ m =>
    rw [wickFaces, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 := (face_jumpRegular hL (leafWords l u) (hg.withLeaf v) (leafEdges_allowed hE v)
      (leafMarks_compl hu) e.succ).jump (shiftLeaves κ) (leafForm_test ha)
    rw [jumpMap_leaf] at h1
    rw [face_leaf hL ((face_jumpRegular hL u hg hE hu e).jump κ ha) h1, sign_face]
    linear_combination ((if l = [] then 1 else 0) *
      (-1) ^ (∑ j ∈ Finset.Iio e, reduced (edgeDegree E h t 0 1) j) *
        ∫ x in cube m L, fixedFace D G E u (jumpAt L v (jumpMap L κ n a)) e L x) *
          leafSign_mul_self h t

/-- **The anomaly of a graph with a leaf**, for any old graph. -/
theorem leaf_anomaly_core : wickAnomaly (leafMarks D) (G.withLeaf v) (leafEdges E)
      (leafWords l u) (jumpMap L (shiftLeaves κ) (n+1) (leafForm a))
        (jumpDifferential L (shiftLeaves κ) (n+1) (leafForm a)) L =
    (if l = [] then 1 else 0) * wickAnomaly D G E u (jumpMap L (moreLeaves κ v) n a)
      (jumpDifferential L (moreLeaves κ v) n a) L := by
  have hK := value_jumpRegular (t := t) hL u hg hE hu
  have h1 := ((value_jumpRegular hL (leafWords l u) (hg.withLeaf v) (leafEdges_allowed hE v)
    (leafMarks_compl hu)).jump_d hL (shiftLeaves κ) (leafForm_test ha)).1
  rw [jumpDifferential_leaf L κ ha] at h1
  have h2 : ∫ x in cube m L, fixedValue D G E u (jumpAt L v (jumpDifferential L κ n a)) x =
      (∫ x in cube m L, fixedValue D G E u (jumpDifferential L (moreLeaves κ v) n a) x) + -1 *
        ∫ x in cube m L, fixedValue D G E u (slopeAt L v (jumpMap L κ n a)) x := by
    have h3 := ((hK.jump_d hL (moreLeaves κ v) ha).1.add_smul
      (hK.jump κ (slopeAt_test v hL ha)) (-1)).2
    rw [← slopeAt_jumpMap, jumpDifferential_more, neg_one_smul, add_neg_cancel_comm] at h3
    rw [jumpDifferential_more]
    exact h3
  rw [wickAnomaly, wickAnomaly, jumpMap_leaf, jumpDifferential_leaf L κ ha, jumpMap_more,
    leaf_faces hL hg hE hu v l ha κ, value_leaf hL (hK.jump_d hL κ ha).1 h1, h2, sign_all]
  linear_combination ((if l = [] then 1 else 0) *
    (-1) ^ (∑ j, reduced (edgeDegree E h t 0 1) j) *
      ((∫ x in cube m L, fixedValue D G E u (jumpDifferential L (moreLeaves κ v) n a) x) + -1 *
        ∫ x in cube m L, fixedValue D G E u (slopeAt L v (jumpMap L κ n a)) x)) *
          leafSign_mul_self h t

end HTProof.Graph.Defect.Intrinsic
end
