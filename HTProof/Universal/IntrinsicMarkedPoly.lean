module

public import HTProof.Universal.IntrinsicPlanePoly

/-!
# The polynomial in the momenta for a graph with a vertex on the defect

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`
and the defect is `ℂ^h × ℝ^t`.

The contribution of a whole graph to the limit of its boundary terms is given by a polynomial in the
momenta of the vertices. If the graph has vertices on the defect and in the bulk, this is
`mixedPoly`. If all vertices are on the defect, it is `purePoly`: the polynomial `planePoly` which
comes from the graph in `ℂ^h × ℝ^t` without a defect. It is zero unless all edges are defect edges
and all derivatives in the shifts are tangential. The polynomial `markedPoly` covers both cases.

* `marked_polynomial`: for a connected graph with `τ(Γ) = 0` and a vertex on the defect, the limit
  `localValue` of the boundary terms is the action of `markedPoly` on the test form. The dimension
  and the codimension of the defect are positive.
* `marked_allowed`: no normal momentum of a vertex on the defect occurs in it.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Filter Topology
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (E : Finset (Fin m)) (q : List (Fin m × Fin (h+r)))

/-- The polynomial of a graph with all vertices on the defect: that of the graph without a defect in
`ℂ^h × ℝ^t`, if all edges are defect edges and the word `q` consists of tangential derivatives, and
zero otherwise. -/
def purePoly (t : ℕ) : Momenta n h r :=
  if he : E = Finset.univ ∧ ∃ w : List (Fin m × Fin h), w.map (extendIndex r) = q then
    planePoly G t r he.2.choose
  else 0

/-- The polynomial `purePoly` contains only tangential momenta. So it lies in `allowedSpan` for
every set `D` of vertices. -/
theorem pure_allowed : purePoly G E q t ∈ allowedSpan D h r := by
  unfold purePoly
  split
  · exact Submodule.smul_mem _ _ (extend_allowed _ _)
  · exact Submodule.zero_mem _

/-- For a connected graph with `τ(Γ) = 0` and all vertices on the defect, the limit of the boundary
terms is the action of `purePoly`. -/
theorem local_pure (hg : G.Connected) (hd : D = Finset.univ) (hv : D.Nonempty)
    (had : E ⊆ G.edgeSet D) (hp₀ : 0 < h+t) (hc : 0 < r+s)
    (ht : tau D G E Finset.univ h t r s = 0) (a : Probe n h t r s) :
    localValue D G E q.get a = action a (purePoly G E q t) := by
  unfold purePoly
  split
  next he =>
    have hm := he.2.choose_spec
    generalize he.2.choose = w at *
    rw [he.1] at had ht
    rw [← hm,he.1]
    exact local_plane w hg hd hv had hp₀ hc ht a
  next he =>
    rw [map_zero,localValue]
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hL =>
      (probe_zero q.get a had (fun z hz => ?_) hL).symm)
    by_cases hy : E = Finset.univ
    · left
      obtain ⟨e,j,hj⟩ := (plane_or_normal q).resolve_left (fun h => he ⟨hy,h⟩)
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hj
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hi,shift_zero D G (had (hy.symm ▸ Finset.mem_univ e)),neg_zero]
    · right
      rw [pure D G (on_ambient D z) hz hc _ hd,ite_eq_right hy]

variable (hg : G.Connected) (hd : D.Nonempty) (had : E ⊆ G.edgeSet D) (hc : 0 < r+s)

/-- The polynomial in the momenta of a connected graph with a vertex on the defect: `mixedPoly` if
there is a vertex in the bulk, and `purePoly` if not. -/
def markedPoly (t : ℕ) (hg : G.Connected) (hd : D.Nonempty)
    (had : E ⊆ G.edgeSet D) (hc : 0 < r+s) : Momenta n h r :=
  if hu : Dᶜ.Nonempty then mixedPoly D G E q.get t hg hd hu had hc else purePoly G E q t

/-- No normal momentum of a vertex on the defect occurs in `markedPoly`. -/
theorem marked_allowed : markedPoly D G E q t hg hd had hc ∈ allowedSpan D h r := by
  unfold markedPoly
  split
  · exact poly_allowed _ _ _ _ _ _ _ _ _
  · exact pure_allowed _ _ _ _

/-- **The contribution of the whole graph is the action of `markedPoly`**, for a connected graph
with `τ(Γ) = 0` and a vertex on the defect. -/
theorem marked_polynomial (hp₀ : 0 < h+t)
    (ht : tau D G E Finset.univ h t r s = 0) (a : Probe n h t r s) :
    localValue D G E q.get a = action a (markedPoly D G E q t hg hd had hc) := by
  unfold markedPoly
  split
  · exact local_polynomial _ _ _ _ _ _ _ _ _ _
  next hu =>
    have hx : D = Finset.univ := by simpa [Finset.nonempty_iff_ne_empty] using hu
    exact local_pure _ _ _ _ hg hx hd had hp₀ hc ht a

end HTProof.Graph.Defect.Intrinsic
end
