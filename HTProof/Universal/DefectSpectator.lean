module

public import HTProof.Analysis.SplitLinear
public import HTProof.Universal.DefectLine

/-!
# The positions of the vertices in a set and of the other vertices

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph. The positions of all vertices are given by those of the vertices in `C` (`Inside`) and
those of the other vertices, which are called the spectators (`Spectators`). In both cases these are
the tangential positions of all vertices of the set and the normal positions of those in the bulk.
This decomposition (`combine`) preserves the volume (`combine_volume`). The position in the bulk of
a vertex of `C` is the same as for the graph induced on `C` (`merge_combine`).

`overSpectators F` is the integral of a function `F` of all positions over the positions of the
spectators. If an integrand is a function `K` of the positions of the vertices in `C` times `F`, its
integral is that of `K` times `overSpectators F` (`integral_overSpectators`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open SplitPositions MeasureTheory
open scoped Classical
variable {n m h t r s : ℕ} (D C : Finset (Fin n))

/-- The vertex number `i` of `C`, as a vertex of the graph. -/
def takeVertex (C : Finset (Fin n)) (i : Fin C.card) := (innerVertex C i).val

/-- Different numbers give different vertices of `C`. -/
theorem takeVertex_inj : Function.Injective (takeVertex C) :=
  Subtype.val_injective.comp (innerVertex C).injective

/-- A vertex of `C` which is numbered as a vertex in the bulk is in the bulk. -/
theorem free_mem (i : Fin (innerMarks D C)ᶜ.card) :
    takeVertex C (outerVertex (innerMarks D C) i) ∈ Dᶜ := by
  apply Finset.mem_compl.mpr
  intro h
  exact Finset.mem_compl.mp (outerVertex (innerMarks D C) i).prop
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

/-- The number, among all vertices in the bulk, of the vertex number `i` of `C` in the bulk. -/
def takeFree (i : Fin (innerMarks D C)ᶜ.card) : Fin Dᶜ.card :=
  (outerVertex D).symm ⟨_,free_mem D C i⟩

/-- Different numbers give different vertices of `C` in the bulk. -/
theorem takeFree_inj : Function.Injective (takeFree D C) := by
  intro i j he
  exact (outerVertex (innerMarks D C)).injective (Subtype.ext
    (takeVertex_inj C (congrArg (fun v : ↥Dᶜ => v.val) ((outerVertex D).symm.injective he))))

/-- The positions of the vertices in `C`: the tangential positions of all of them and the normal
positions of those in the bulk. -/
abbrev Inside (h t r s : ℕ) := JointSpace C.card (innerMarks D C)ᶜ.card h t r s

/-- The positions of the spectators, that is, of the vertices which are not in `C`: the tangential
positions of all of them and the normal positions of those in the bulk. -/
abbrev Spectators (h t r s : ℕ) :=
  (Rest (takeVertex C) → Space h t) × (Rest (takeFree D C) → Space r s)

/-- The positions of all vertices, from those of the vertices in `C` and those of the spectators. -/
def combine (h t r s : ℕ) :
    (Inside D C h t r s × Spectators D C h t r s) ≃ᵐ JointSpace n Dᶜ.card h t r s :=
  together _ _ (takeVertex_inj C) (takeFree_inj D C) (Space h t) (Space r s)

/-- The decomposition of the positions preserves the volume. -/
theorem combine_volume : MeasurePreserving (combine D C h t r s) volume volume :=
  together_volume (A := Space h t) (B := Space r s) (takeVertex C) (takeVertex_inj C)
    (takeFree D C) (takeFree_inj D C)

/-- The normal position of a vertex of `C` depends only on the positions of the vertices in `C`. It
is zero if the vertex is on the defect. -/
theorem normal_combine (x : Inside D C h t r s) (w : Spectators D C h t r s) (i : Fin C.card) :
    anchorPos _ r s (combine D C h t r s (x,w)).2 (collapse D (innerVertex C i)) =
      anchorPos _ r s x.2 (collapse (innerMarks D C) i) := by
  by_cases hi : i ∈ innerMarks D C
  · rw [pinned_zero _ _ (Finset.mem_filter.mp hi).2,pinned_zero _ _ hi]
  obtain ⟨j,hj⟩ := (outerVertex (innerMarks D C)).surjective ⟨i,Finset.mem_compl.mpr hi⟩
  have h : (outerVertex (innerMarks D C) j).val = i := congrArg Subtype.val hj
  have he : (outerVertex D (takeFree D C j)).val =
      (innerVertex C (outerVertex (innerMarks D C) j)).val := by
    simp [takeFree,takeVertex]
  rw [← h,← he,collapse_outer,collapse_outer,anchorPos_castSucc,anchorPos_castSucc]
  exact join_left _ (takeFree_inj D C) (x.2,w.2) j

/-- The position in the bulk of a vertex of `C` depends only on the positions of the vertices in
`C`. It is the same as for the graph induced on `C`. -/
theorem merge_combine (x : Inside D C h t r s) (w : Spectators D C h t r s) (i : Fin C.card) :
    merge D h t r s (combine D C h t r s (x,w)) (innerVertex C i) =
      merge (innerMarks D C) h t r s x i := by
  have he : (combine D C h t r s (x,w)).1 (innerVertex C i) = x.1 i :=
    join_left _ (takeVertex_inj C) (x.1,w.1) i
  let glue := fun v : Space h t => fun p : Space r s =>
    (Fin.append v.1 p.1, Fin.append v.2 p.2)
  exact congrArg₂ glue he (normal_combine D C x w i)

/-- The point of the induced graph `G[C]` which belongs to given positions and times of `G` is given
by the positions of the vertices in `C` and the times of the edges of `G[C]`. -/
theorem combine_subpoint (G : Graph n m) (x : Inside D C h t r s) (w : Spectators D C h t r s)
    (τ : Times m) :
    subpoint G C (ambient D (combine D C h t r s (x,w),τ)) =
      ambient (innerMarks D C) (x,fun i => τ (G.innerEdge C i)) :=
  Prod.ext (funext (merge_combine D C x w)) rfl

/-- **Fubini's theorem for the decomposition**: the integral over all positions is the integral over
the positions of the spectators, followed by that over the positions of the vertices in `C`. -/
theorem position_fubini {f : JointSpace n Dᶜ.card h t r s → ℂ} (hf : Integrable f) :
    (∫ z, f z) = ∫ x, ∫ w, f (combine D C h t r s (x,w)) := by
  have hm := combine_volume (h := h) (t := t) (r := r) (s := s) D C
  rw [← hm.integral_comp' f]
  exact integral_prod (μ := (volume : Measure (Inside D C h t r s)))
    (ν := (volume : Measure (Spectators D C h t r s)))
    (fun z : Inside D C h t r s × Spectators D C h t r s => f (combine D C h t r s z))
    (hm.integrable_comp_of_integrable hf)

/-- The integral over the positions of the spectators is an integrable function of the positions of
the vertices in `C`. -/
theorem spectator_integrable {f : JointSpace n Dᶜ.card h t r s → ℂ} (hf : Integrable f) :
    Integrable (fun x : Inside D C h t r s => ∫ w, f (combine D C h t r s (x,w))) := by
  have hh : Integrable (fun z => f (combine D C h t r s z))
      ((volume : Measure (Inside D C h t r s)).prod (volume : Measure (Spectators D C h t r s))) :=
    (combine_volume D C).integrable_comp_of_integrable hf
  exact hh.integral_prod_left

/-- The points of the bulk `ℂ^(h+r) × ℝ^(t+s)` at which the vertices lie, as a linear function of
the positions of the vertices in `C` and of those of the spectators. -/
def place (h t r s : ℕ) :
    (Inside D C h t r s × Spectators D C h t r s) →L[ℝ] Positions n (h+r) (t+s) :=
  (merge D h t r s).comp (rejoin _ (takeVertex_inj C) _ (takeFree_inj D C))

/-- The map `place` is the decomposition `combine`, followed by the map `merge` from the
configurations to the positions in the bulk. -/
theorem place_apply (z : Inside D C h t r s × Spectators D C h t r s) :
    place D C h t r s z = merge D h t r s (combine D C h t r s z) := rfl

/-- The integral of a function `F` of all positions over the positions of the spectators, as a
function of the positions `x` of the vertices in `C`. -/
def overSpectators (F : Positions n (h+r) (t+s) → ℂ) (x : Inside D C h t r s) : ℂ :=
  ∫ w : Spectators D C h t r s, F (place D C h t r s (x,w))

/-- **Fubini's theorem for the spectators**, if the integrand is a function `K` of the positions of
the vertices in `C` times a function `F` of all positions. -/
theorem integral_overSpectators {f : JointSpace n Dᶜ.card h t r s → ℂ} (hf : Integrable f)
    {K : Inside D C h t r s → ℂ} {F : Positions n (h+r) (t+s) → ℂ}
    (he : ∀ x w, f (combine D C h t r s (x,w)) = K x * F (place D C h t r s (x,w))) :
    Integrable (fun x => K x * overSpectators D C F x) ∧
      ∫ z, f z = ∫ x, K x * overSpectators D C F x := by
  have hh (x : Inside D C h t r s) :
      ∫ w, f (combine D C h t r s (x,w)) = K x * overSpectators D C F x := by
    simp only [he,overSpectators,integral_const_mul]
  have hi := spectator_integrable D C hf
  simp only [hh] at hi
  refine ⟨hi,(position_fubini D C hf).trans ?_⟩
  simp only [hh]

end HTProof.Graph.Defect
end
