module

public import HTProof.Universal.DefectSplit
public import HTProof.Universal.GraphClosed

/-!
# The one-forms of a graph with bulk and defect edges

Layer U, for statement U1 of `SPEC.md` with a defect (section 7).

Let `x` be the difference of the positions of the ends of an edge, `t` its Schwinger time, and
`y = x̄ / t`, `s = x^ℝ / √t`. The propagator of a bulk edge is a Gaussian times the product of the
one-forms `dy^a` and `ds^b` in all directions. For a defect edge there are only the directions along
the defect. The file lists these one-forms on the space of all positions and times: `block` for one
edge and `blocks` for all edges in their order.

* `poly`: the coefficients of the product of these one-forms have polynomial growth in the
  positions.
* `spanAt`: the linear span of their values at a point. It contains `dy^a` and `ds^b` for every
  direction of a bulk edge, and for the directions of a defect edge along the defect (`has_y`,
  `has_s`).

The differential of the Gaussian is treated in `IntrinsicLog.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann
variable (E : Finset (Fin m)) {k : ℕ}

/-- The one-forms `dy^a` and `ds^b` in the propagator of the edge `e`. For an edge in `E`, that is,
a defect edge, they are those in the directions along the defect. -/
def block (h t r s : ℕ) (e : Fin m) :
    List (Form (X n m h t r s) (J n m h t r s)) :=
  let F := graphFrame n m (h+r) (t+s)
  if e ∈ E then formsAlong F ((along h t r s).comp (G.edgeMap e))
  else formsAlong F (G.edgeMap e)

/-- The one-forms of all edges, in the order of the edges. -/
def blocks (h t r s : ℕ) := (List.ofFn (block G E h t r s)).flatten

/-- The one-forms of an edge are among those of a bulk edge with the same ends and the same time. -/
theorem block_sub (e : Fin m) :
    block G E h t r s e ⊆ formsAlong (graphFrame n m (h+r) (t+s)) (G.edgeMap e) := by
  intro u hu
  simp only [block] at hu
  split at hu
  · rcases List.mem_append.mp hu with hy|hs
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
      exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨Fin.castAdd r i,rfl⟩)
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨Fin.castAdd s i,rfl⟩)
  · exact hu

/-- The coefficients of the product of the one-forms of all edges are differentiable at positive
times, and they and their derivatives have polynomial growth in the positions. -/
theorem poly : Form.PolyCoeff (posTimes m) (blocks G E h t r s).prod := by
  refine Form.PolyCoeff.list_prod _ fun u hu => ?_
  obtain ⟨l,hl,hul⟩ := List.mem_flatten.mp hu
  obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hl
  exact polyCoeff_formsAlong (G.edgeMap e) e (fun _ => rfl) u (block_sub G E e hul)

variable {p : X n m h t r s}

/-- The linear span of the values of the one-forms of all edges at the point `p`. -/
def spanAt (p : X n m h t r s) :=
  Submodule.span ℂ {b | ∃ u ∈ blocks G E h t r s, b = u p}

/-- The values of the one-forms of each edge at the point `p` lie in the span. -/
theorem in_span {e : Fin m} {u : Form (X n m h t r s) (J n m h t r s)}
    (hu : u ∈ block G E h t r s e) : u p ∈ spanAt G E p :=
  Submodule.subset_span ⟨u,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨e,rfl⟩,hu⟩,rfl⟩

/-- The span contains the differential of the function `y^a` of the edge `e`, if `e` is a bulk edge
or if the direction `a` is along the defect. -/
theorem has_y (e : Fin m) (a : Fin (h+r)) (ha : e ∈ E → a.val < h) :
    Form.d (graphFrame n m (h+r) (t+s))
      (Form.ofFun fun p => yCoord a (G.edgeMap e p)) p ∈ spanAt G E p := by
  apply in_span G E (e := e)
  simp only [block]
  split
  · rename_i he
    have hh : a = Fin.castAdd r ⟨a.val,ha he⟩ := rfl
    rw [hh]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨_,rfl⟩)
  · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨a,rfl⟩)

/-- The span contains the differential of the function `s^b` of the edge `e`, if `e` is a bulk edge
or if the direction `b` is along the defect. -/
theorem has_s (e : Fin m) (b : Fin (t+s)) (hb : e ∈ E → b.val < t) :
    Form.d (graphFrame n m (h+r) (t+s))
      (Form.ofFun fun p => sCoord b (G.edgeMap e p)) p ∈ spanAt G E p := by
  apply in_span G E (e := e)
  simp only [block]
  split
  · rename_i he
    have hh : b = Fin.castAdd s ⟨b.val,hb he⟩ := rfl
    rw [hh]
    exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨_,rfl⟩)
  · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨b,rfl⟩)

end HTProof.Graph.Defect.Intrinsic
end
