module

public import HTProof.Analysis.SingleCoordinate
public import HTProof.Universal.DefectContract
public import HTProof.Universal.DefectSpectator

/-!
# The vertices and positions of the contracted graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Contract the vertices in `C` to
one new vertex, which is the last one of the contracted graph. The other vertices of the contracted
graph are those outside `C` (`restVertex`). This file describes the coordinates of its positions:

* The positions along the defect are those of the new vertex and of the vertices outside `C`
  (`rootTangent`).
* The normal positions are those of the vertices in the bulk. If `C` contains a vertex on the
  defect, the new vertex lies on the defect, and these are the vertices in the bulk outside `C`
  (`restFree`, `marked_free`, `markedNormal`).
* If `C` contains no vertex on the defect, the new vertex lies in the bulk (`rootFree`), and its
  normal position is added to these (`bulk_free`, `bulkNormal`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open SplitPositions MeasureTheory

/-- The vertices of the graph induced on `C` are the vertices in `C`. -/
theorem take_range (v : Fin n) : v ∈ Set.range (takeVertex C) ↔ v ∈ C := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (innerVertex C i).prop
  · exact fun hv => ⟨(innerVertex C).symm ⟨v,hv⟩,by simp [takeVertex]⟩

/-- A vertex outside `C` as a vertex of the contracted graph. -/
def restVertex (i : Rest (takeVertex C)) := collapse C i.val

/-- Different vertices outside `C` are different in the contracted graph. -/
theorem rest_inj : Function.Injective (restVertex C) := by
  intro i j he
  exact Subtype.ext (((collapse_eq C).mp he).resolve_right fun h => i.prop ((take_range C _).mpr h.1))

/-- The vertices outside `C` are all vertices of the contracted graph but the new one. -/
theorem rest_range (v : Fin (Cᶜ.card+1)) : v ∈ Set.range (restVertex C) ↔ v ≠ Fin.last _ := by
  constructor
  · rintro ⟨j,rfl⟩ he
    exact j.prop ((take_range C _).mpr ((collapse_last C _).mp he))
  · induction v using Fin.lastCases with
    | last => exact fun h => (h rfl).elim
    | cast i =>
      exact fun _ => ⟨⟨(outerVertex C i).val,mt (take_range C _).mp
        (Finset.mem_compl.mp (outerVertex C i).prop)⟩,collapse_outer C i⟩

/-- A vertex in the bulk is a vertex of the graph induced on `C` if and only if it lies in `C`. -/
theorem free_range (j : Fin Dᶜ.card) :
    j ∈ Set.range (takeFree D C) ↔ (outerVertex D j).val ∈ C := by
  constructor
  · rintro ⟨i,rfl⟩
    simp only [takeFree,OrderIso.apply_symm_apply]
    exact (innerVertex C _).prop
  · intro hj
    obtain ⟨i,hi⟩ := (innerVertex C).surjective ⟨_,hj⟩
    have hn : i ∈ (innerMarks D C)ᶜ := by
      rw [Finset.mem_compl,innerMarks,Finset.mem_filter,hi]
      exact fun h => Finset.mem_compl.mp (outerVertex D j).prop h.2
    obtain ⟨k,hk⟩ := (outerVertex (innerMarks D C)).surjective ⟨i,hn⟩
    refine ⟨k,(outerVertex D).injective (Subtype.ext ?_)⟩
    simp [takeFree,takeVertex,hk,hi]

/-- A vertex in the bulk outside `C` lies in the bulk in the contracted graph. -/
theorem spectator_free (i : Rest (takeFree D C)) :
    collapse C (outerVertex D i.val) ∈ (outerMarks D C)ᶜ := by
  rw [Finset.mem_compl,outerMarks,Finset.mem_image]
  rintro ⟨v,hv,he⟩
  rcases (collapse_eq C).mp he with rfl|hh
  · exact Finset.mem_compl.mp (outerVertex D i.val).prop hv
  · exact i.prop ((free_range D C _).mpr hh.2)

/-- A vertex in the bulk outside `C`, as one of the vertices in the bulk of the contracted graph. -/
def restFree (i : Rest (takeFree D C)) :=
  (outerVertex (outerMarks D C)).symm ⟨_,spectator_free D C i⟩

/-- The vertex of the contracted graph given by `restFree` is the image of the vertex outside
`C`. -/
theorem restFree_val (i : Rest (takeFree D C)) :
    (outerVertex (outerMarks D C) (restFree D C i)).val =
      collapse C (outerVertex D i.val) := by simp [restFree]

/-- Different vertices in the bulk outside `C` are different in the contracted graph. -/
theorem restFree_inj : Function.Injective (restFree D C) := by
  intro i j he
  have hh := congrArg (fun x => (outerVertex (outerMarks D C) x).val) he
  rw [restFree_val,restFree_val,collapse_eq] at hh
  exact Subtype.ext ((outerVertex D).injective (Subtype.ext
    (hh.resolve_right fun h => i.prop ((free_range D C _).mpr h.1))))

/-- The vertices given by `restFree` are all vertices in the bulk of the contracted graph but the
new one. -/
theorem restFree_range (i : Fin (outerMarks D C)ᶜ.card) :
    i ∈ Set.range (restFree D C) ↔ (outerVertex (outerMarks D C) i).val ≠ Fin.last _ := by
  constructor
  · rintro ⟨j,rfl⟩
    rw [restFree_val,Ne,collapse_last,← free_range]
    exact j.prop
  · intro hi
    obtain ⟨j,hj⟩ := (rest_range C _).mpr hi
    have hm : j.val ∈ Dᶜ := Finset.mem_compl.mpr fun h =>
      Finset.mem_compl.mp (outerVertex (outerMarks D C) i).prop
        (hj ▸ show restVertex C j ∈ outerMarks D C from Finset.mem_image_of_mem _ h)
    obtain ⟨k,hk⟩ := (outerVertex D).surjective ⟨_,hm⟩
    have hn : k ∉ Set.range (takeFree D C) := by
      rw [free_range,hk]
      exact mt (take_range C _).mpr j.prop
    refine ⟨⟨k,hn⟩,(outerVertex _).injective (Subtype.ext ?_)⟩
    rw [restFree_val]
    change collapse C (outerVertex D k) = _
    rw [hk]
    exact hj

/-- If `C` contains a vertex on the defect, the vertices in the bulk of the contracted graph are
those in the bulk outside `C`. -/
theorem marked_free (hd : (innerMarks D C).Nonempty) : Function.Bijective (restFree D C) :=
  ⟨restFree_inj D C,fun i => (restFree_range D C i).mpr (fun he =>
    Finset.mem_compl.mp (outerVertex (outerMarks D C) i).prop
      (he.symm ▸ root_marked.mpr (innerMarks_nonempty.mp hd)))⟩

/-- The new vertex as one of the vertices in the bulk of the contracted graph, if `C` contains no
vertex on the defect. -/
def rootFree (hd : innerMarks D C = ∅) :=
  (outerVertex (outerMarks D C)).symm ⟨Fin.last _,Finset.mem_compl.mpr fun h =>
    Finset.not_nonempty_iff_eq_empty.mpr hd (innerMarks_nonempty.mpr (root_marked.mp h))⟩

/-- The vertex of the contracted graph given by `rootFree` is the new one. -/
theorem rootFree_val (hd : innerMarks D C = ∅) :
    (outerVertex (outerMarks D C) (rootFree D C hd)).val = Fin.last _ := by simp [rootFree]

/-- If `C` contains no vertex on the defect, the vertices in the bulk of the contracted graph are
the new one and those in the bulk outside `C`. -/
theorem bulk_free (hd : innerMarks D C = ∅) (i : Fin (outerMarks D C)ᶜ.card) :
    i ∈ Set.range (restFree D C) ↔ i ≠ rootFree D C hd := by
  rw [restFree_range,← rootFree_val D C hd]
  exact not_congr (Subtype.val_injective.comp (outerVertex (outerMarks D C)).injective).eq_iff

/-- The positions along the defect of the vertices of the contracted graph, from that of the new
vertex and those of the vertices outside `C`. -/
def rootTangent (h t : ℕ) := extra _ _ (rest_inj C) (rest_range C) (Space h t)

/-- The normal positions of the vertices of the contracted graph if `C` contains a vertex on the
defect: those of the vertices in the bulk outside `C`. -/
def markedNormal (hd : (innerMarks D C).Nonempty) (r s : ℕ) :=
  MeasurableEquiv.piCongrLeft (fun _ => Space r s) (Equiv.ofBijective _ (marked_free D C hd))

/-- The normal positions of the vertices of the contracted graph if `C` contains no vertex on the
defect: that of the new vertex and those of the vertices in the bulk outside `C`. -/
def bulkNormal (hd : innerMarks D C = ∅) (r s : ℕ) :=
  extra _ _ (restFree_inj D C) (bulk_free D C hd) (Space r s)

/-- The map `markedNormal` gives every vertex in the bulk outside `C` its normal position. -/
theorem markedNormal_apply (hd : (innerMarks D C).Nonempty)
    (w : Rest (takeFree D C) → Space r s) (i : Rest (takeFree D C)) :
    markedNormal D C hd r s w (restFree D C i) = w i :=
  MeasurableEquiv.piCongrLeft_apply_apply _ (β := fun _ => Space r s) w i

end HTProof.Graph.Defect
end
