module

public import HTProof.Universal.Wall.LeafConverges

/-!
# The value and the upper faces of a graph with a leaf

Layer U, for statement D13 of `SPEC.md`. The bulk is `ℂ^h × ℝ^(t+1)` and the wall is where the last
real coordinate is zero. A graph gets a leaf at the vertex `v`: one more vertex on the wall and an
edge from it to `v`. At fixed times of the other edges the integral over the wall and over the time
of the new edge, up to `L`, is known (`LeafValue.lean`): it gives the function
`jump L u = ½ sign u - ½ erf(u/√L)` of the height `u` of `v` and the sign `(-1)^(h+t)`. All
integrals converge absolutely (`LeafConverges.lean`), so that the times can be integrated in any
order. This gives the value of the graph with the leaf (`leaf_value_core`), and the integrals over
the upper faces of the edges of the old graph (`face_leaf`).

If the new edge has holomorphic derivatives, then the result is zero. The old graph may already have
functions `jump` in its test form, and it may have no vertices on the wall and no edges.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann MeasureTheory WallLeaf
open scoped Classical

variable {n m k h t : ℕ} {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)}
  {u : Fin k → Fin m × Fin (h+0)} {L : ℝ} (hL : 0 < L)
include hL

section Forms

variable {v : Fin n} {l : List (Fin (h+0))} {b : TestForm n (h+0) (t+1)}

/-- The value of a graph with a leaf, for a form with convergent integrals. -/
theorem value_leaf (hb : ValueConverges D G E u b L)
    (hb' : ValueConverges (leafMarks D) (G.withLeaf v) (leafEdges E) (leafWords l u)
      (leafForm b) L) :
    ∫ x in cube (m+1) L, fixedValue (leafMarks D) (G.withLeaf v) (leafEdges E) (leafWords l u)
      (leafForm b) x = (if l = [] then 1 else 0) * (leafSign h t *
        ∫ x in cube m L, fixedValue D G E u (jumpAt L v b) x) := by
  refine (cube_cons hb'.times).2.trans ?_
  rw [← integral_const_mul, ← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_cube m L) fun x hx =>
    fixedValue_leaf hL hx (hb.fibre x hx)

/-- The upper face of an old edge for a graph with a leaf. -/
theorem face_leaf {G : Graph n (m+1)} {E : Finset (Fin (m+1))} {u : Fin k → Fin (m+1) × Fin (h+0)}
    {e : Fin (m+1)} (hb : FaceConverges D G E u b L e) (hb' : FaceConverges (leafMarks D)
      (G.withLeaf v) (leafEdges E) (leafWords l u) (leafForm b) L e.succ) :
    ∫ x in cube (m+1) L, fixedFace (leafMarks D) (G.withLeaf v) (leafEdges E) (leafWords l u)
      (leafForm b) e.succ L x = (if l = [] then 1 else 0) * (leafSign h t *
        ∫ x in cube m L, fixedFace D G E u (jumpAt L v b) e L x) := by
  refine (cube_cons hb'.times).2.trans ?_
  rw [← integral_const_mul, ← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_cube m L) fun x hx =>
    fixedFace_leaf hL hx (hb.fibre x hx)

end Forms

variable (hg : G.Connected) (hE : E ⊆ G.edgeSet D) (hu : Dᶜ.Nonempty) (v : Fin n)
  (l : List (Fin (h+0))) {a : TestForm n (h+0) (t+1)} (ha : IsTestData a) (κ : ℕ → ℕ)
include hg hE hu ha

/-- **The value of a graph with a leaf**, with `κ w` further leaves at each vertex `w` of the old
graph. -/
theorem leaf_value_core :
    ∫ x in cube (m+1) L, fixedValue (leafMarks D) (G.withLeaf v) (leafEdges E) (leafWords l u)
        (jumpMap L (shiftLeaves κ) (n+1) (leafForm a)) x =
      (if l = [] then 1 else 0) * (leafSign h t *
        ∫ x in cube m L, fixedValue D G E u (jumpMap L (moreLeaves κ v) n a) x) := by
  have h1 := (value_jumpRegular hL (leafWords l u) (hg.withLeaf v) (leafEdges_allowed hE v)
    (leafMarks_compl hu)).jump (shiftLeaves κ) (leafForm_test ha)
  rw [jumpMap_leaf] at h1 ⊢
  rw [jumpMap_more]
  exact value_leaf hL ((value_jumpRegular hL u hg hE hu).jump κ ha) h1

end HTProof.Graph.Defect.Intrinsic
end
