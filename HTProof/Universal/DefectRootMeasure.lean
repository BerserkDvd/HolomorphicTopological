module

public import HTProof.Universal.DefectQuotient
public import HTProof.Universal.DefectRest

/-!
# Coordinates on the positions of the contracted graph which preserve the volume

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The positions of the graph in
which the vertices in `C` are contracted are given by the position of the new vertex and those of
the vertices outside `C`:

* `markedChart`: if `C` contains a vertex on the defect, the new vertex is at a point of the defect;
* `bulkChart`: if it does not, the new vertex is at a point of the bulk. This point is split into
  its components along the defect and normal to it.

Both maps preserve the volume (`markedChart_volume`, `bulkChart_volume`), and they give the
positions `quotientPosition` at which the integrand of the contracted graph is evaluated
(`markedChart_eq`, `bulkChart_eq`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open SplitPositions MeasureTheory

/-- The positions of the contracted graph from the point of the defect at which the new vertex is,
and the positions of the vertices outside `C`. Here `C` contains a vertex on the defect. -/
def markedChart (hd : (innerMarks D C).Nonempty) (h t r s : ℕ) :
    (Space h t × Spectators D C h t r s) ≃ᵐ Config (outerMarks D C) h t r s :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((rootTangent C h t).prodCongr (markedNormal D C hd r s))

/-- The positions of the contracted graph from the point of the bulk at which the new vertex is, and
the positions of the vertices outside `C`. Here `C` contains no vertex on the defect. -/
def bulkChart (hd : innerMarks D C = ∅) (h t r s : ℕ) :
    (Space (h+r) (t+s) × Spectators D C h t r s) ≃ᵐ Config (outerMarks D C) h t r s :=
  (((joinSpace h t r s).symm.prodCongr (MeasurableEquiv.refl (Spectators D C h t r s))).trans SplitPositions.exchange).trans
    ((rootTangent C h t).prodCongr (bulkNormal D C hd r s))

/-- The map `markedChart` preserves the volume. -/
theorem markedChart_volume (hd : (innerMarks D C).Nonempty) :
    MeasurePreserving (markedChart D C hd h t r s) volume volume := by
  have hv : MeasurePreserving (rootTangent C h t) volume volume :=
    extra_volume _ _ _ _
  have hw : MeasurePreserving (markedNormal D C hd r s) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => Space r s) (Equiv.ofBijective _ (marked_free D C hd))
  exact (hv.prod hw).comp (volume_preserving_prodAssoc.symm _)

/-- The map `bulkChart` preserves the volume. -/
theorem bulkChart_volume (hd : innerMarks D C = ∅) :
    MeasurePreserving (bulkChart D C hd h t r s) volume volume := by
  have hv : MeasurePreserving (rootTangent C h t) volume volume :=
    extra_volume _ _ _ _
  have hw : MeasurePreserving (bulkNormal D C hd r s) volume volume :=
    extra_volume _ _ _ _
  exact (hv.prod hw).comp (exchange_volume.comp
    (((joinSpace_volume (h := h) (t := t) (r := r) (s := s)).symm _).prod (MeasurePreserving.id (volume : Measure (Spectators D C h t r s)))))

/-- The point of the bulk at which a vertex lies is given by its components along the defect and
normal to it. -/
theorem merge_parts (x : Config D h t r s) (v : Fin n) :
    merge D h t r s x v =
      joinSpace h t r s (x.1 v,anchorPos _ r s x.2 (collapse D v)) :=
  (joinSpace_apply _ _).symm

/-- The normal position of a vertex outside `C` is the same in the contracted graph. -/
theorem rest_normal (y : Fin (outerMarks D C)ᶜ.card → Space r s)
    (w : Rest (takeFree D C) → Space r s) (hy : ∀ i, y (restFree D C i) = w i)
    (b : Fin (innerMarks D C)ᶜ.card → Space r s) (v : Rest (takeVertex C)) :
    anchorPos _ r s y (collapse (outerMarks D C) (restVertex C v)) =
      anchorPos _ r s (join _ (takeFree_inj D C) (Space r s) (b,w)) (collapse D v.val) := by
  by_cases hv : v.val ∈ D
  · rw [pinned_zero D _ hv,pinned_zero (outerMarks D C) _
      (show restVertex C v ∈ outerMarks D C from Finset.mem_image_of_mem _ hv)]
  obtain ⟨j,hj⟩ := (outerVertex D).surjective ⟨_,Finset.mem_compl.mpr hv⟩
  have hj' : (outerVertex D j).val = v.val := congrArg Subtype.val hj
  have hn : j ∉ Set.range (takeFree D C) := by
    rw [free_range,hj']
    exact mt (take_range C _).mpr v.prop
  let i : Rest (takeFree D C) := ⟨j,hn⟩
  have he : (outerVertex (outerMarks D C) (restFree D C i)).val = restVertex C v := by
    rw [restFree_val]
    exact congrArg (collapse C) hj'
  rw [← he,collapse_outer,anchorPos_castSucc,hy,← hj',collapse_outer,anchorPos_castSucc]
  exact (join_right _ (takeFree_inj D C) (b,w) i).symm

/-- The position of a vertex outside `C` is the same in the contracted graph. -/
theorem rest_merge (p : Space h t) (w : Spectators D C h t r s)
    (y : Fin (outerMarks D C)ᶜ.card → Space r s) (hy : ∀ i, y (restFree D C i) = w.2 i)
    (b : Inside D C h t r s) (v : Rest (takeVertex C)) :
    merge (outerMarks D C) h t r s (rootTangent C h t (p,w.1),y) (restVertex C v) =
      place D C h t r s (b,w) v.val := by
  rw [place_apply,merge_parts,merge_parts]
  change joinSpace h t r s (rootTangent C h t (p,w.1) (restVertex C v),
    anchorPos _ r s y (collapse (outerMarks D C) (restVertex C v))) =
      joinSpace h t r s (join _ (takeVertex_inj C) _ (b.1,w.1) v.val,
        anchorPos _ r s (join _ (takeFree_inj D C) _ (b.2,w.2)) (collapse D v.val))
  rw [rootTangent,extra_old,rest_normal D C y w.2 hy,join_right _ (takeVertex_inj C) (b.1,w.1) v]

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The positions of the contracted graph agree with `quotientPosition`, if the new vertex is at the
point of the orbit. -/
theorem chart_eq (O : Orbit (innerMarks D C) h t r s W) (z : W × Spectators D C h t r s)
    (p : Space h t) (y : Fin (outerMarks D C)ᶜ.card → Space r s)
    (hy : ∀ i, y (restFree D C i) = z.2.2 i)
    (hr : joinSpace h t r s (p,anchorPos _ r s y (collapse (outerMarks D C) (Fin.last _))) =
      O.e z.1) :
    merge (outerMarks D C) h t r s (rootTangent C h t (p,z.2.1),y) =
      quotientPosition D C O z := by
  funext i
  by_cases hi : i = Fin.last _
  · rw [hi,quotientPosition,Fin.snoc_last,merge_parts]
    change joinSpace h t r s (rootTangent C h t (p,z.2.1) (Fin.last _),_) = _
    rw [rootTangent,extra_root]
    exact hr
  obtain ⟨v,rfl⟩ := (rest_range C i).mpr hi
  rw [rest_merge D C p z.2 y hy (O.ρ z.1) v]
  exact congrFun (quotient_place D C O z) v.val

/-- The map `markedChart` gives the positions `quotientPosition` for the orbit of translations along
the defect. -/
theorem markedChart_eq {v : Fin C.card} (hv : v ∈ innerMarks D C)
    (z : Space h t × Spectators D C h t r s) :
    merge (outerMarks D C) h t r s (markedChart D C ⟨v,hv⟩ h t r s z) =
      quotientPosition D C (markedOrbit h t r s hv) z := by
  refine chart_eq D C _ z z.1 (markedNormal D C ⟨v,hv⟩ r s z.2.2)
    (markedNormal_apply _ _ _ _) ?_
  rw [pinned_zero _ _ (root_marked.mpr (innerMarks_nonempty.mp ⟨v,hv⟩)),joinSpace_apply]
  rfl

/-- The map `bulkChart` gives the positions `quotientPosition` for the orbit of all translations of
the bulk. -/
theorem bulkChart_eq (hd : innerMarks D C = ∅)
    (O : Orbit (innerMarks D C) h t r s (Space (h+r) (t+s))) (ho : ∀ z, O.e z = z)
    (z : Space (h+r) (t+s) × Spectators D C h t r s) :
    merge (outerMarks D C) h t r s (bulkChart D C hd h t r s z) =
      quotientPosition D C O z := by
  let a := (joinSpace h t r s).symm z.1
  refine chart_eq D C O z a.1 (bulkNormal D C hd r s (a.2,z.2.2))
    (extra_old _ _ _ _ _) ?_
  rw [← rootFree_val D C hd,collapse_outer,anchorPos_castSucc,bulkNormal,extra_root,ho]
  exact (joinSpace h t r s).apply_symm_apply z.1

end HTProof.Graph.Defect
end
