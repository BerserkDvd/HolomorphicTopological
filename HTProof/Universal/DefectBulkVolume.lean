module

public import HTProof.Analysis.AppendVolume
public import HTProof.Universal.DefectInducedLimit

/-!
# The measure on the positions if no vertex lies on the defect

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The integral of a graph with
vertices on the defect runs over the positions of all vertices along the defect and the normal
positions of the vertices in the bulk. If no vertex lies on the defect, these coordinates describe
the positions of all vertices in the bulk `ℂ^(h+r) × ℝ^(t+s)`, and the change of coordinates
preserves the measure (`mergeEmpty`, `mergeEmpty_volume`). So the integral is the usual one over the
positions in the bulk (`bulk_integral`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory SplitPositions
open scoped Classical

variable {n h t r s : ℕ}

/-- The point of the bulk with given coordinates along and normal to the defect. -/
def joinSpace (h t r s : ℕ) :
    (Space h t × Space r s) ≃ᵐ Space (h+r) (t+s) :=
  SplitPositions.exchange.trans ((SplitPositions.append ℂ h r).prodCongr (SplitPositions.append ℝ t s))

/-- The map from the coordinates along and normal to the defect to the bulk preserves the
measure. -/
theorem joinSpace_volume : MeasurePreserving (joinSpace h t r s) volume volume :=
  (append_volume.prod append_volume).comp exchange_volume

/-- The coordinates of the point `joinSpace h t r s (x, y)` are those of `x` followed by those of
`y`. -/
theorem joinSpace_apply (x : Space h t) (y : Space r s) :
    joinSpace h t r s (x,y) = (Fin.append x.1 y.1,Fin.append x.2 y.2) :=
  Prod.ext (append_apply x.1 y.1) (append_apply x.2 y.2)

/-- The empty set of vertices: no vertex lies on the defect. -/
abbrev emptySet (n : ℕ) : Finset (Fin n) := ∅

/-- The bijection from the numbers of the vertices outside the empty set to all vertices. -/
def freeEquiv (n : ℕ) : Fin (emptySet n)ᶜ.card ≃ Fin n :=
  (outerVertex (emptySet n)).toEquiv.trans
    (Equiv.subtypeUnivEquiv (fun i => by simp [emptySet]))

/-- The normal positions of all vertices, from those of the vertices outside the empty set. -/
def freePositions (n r s : ℕ) :
    Positions (emptySet n)ᶜ.card r s ≃ᵐ Positions n r s :=
  MeasurableEquiv.piCongrLeft (fun _ => Space r s) (freeEquiv n)

/-- The values of `freePositions` are the normal positions in the sense of `merge`. -/
theorem freePositions_apply (y : Positions (emptySet n)ᶜ.card r s) (v : Fin n) :
    freePositions n r s y v = anchorPos _ r s y (collapse (emptySet n) v) := by
  obtain ⟨i,rfl⟩ := (freeEquiv n).surjective v
  have he : freePositions n r s y (freeEquiv n i) = y i :=
    MeasurableEquiv.piCongrLeft_apply_apply _ (β := fun _ => Space r s) y i
  rw [he,show freeEquiv n i = (outerVertex (emptySet n) i).val from rfl,
    collapse_outer,anchorPos_castSucc]

/-- The positions of all vertices in the bulk, from their coordinates along and normal to the
defect, if no vertex lies on the defect. -/
def mergeEmpty (n h t r s : ℕ) :
    Config (emptySet n) h t r s ≃ᵐ Positions n (h+r) (t+s) :=
  ((MeasurableEquiv.refl _).prodCongr (freePositions n r s)).trans
    (SplitPositions.zip n (joinSpace h t r s))

/-- The change of coordinates `mergeEmpty` preserves the measure. -/
theorem mergeEmpty_volume : MeasurePreserving (mergeEmpty n h t r s) volume volume :=
  ((MeasurePreserving.id (volume : Measure (Positions n h t))).prod
    (volume_measurePreserving_piCongrLeft (fun _ => Space r s) (freeEquiv n))).trans
      (zip_volume joinSpace_volume)

/-- If no vertex lies on the defect, `mergeEmpty` is the map `merge`. -/
theorem mergeEmpty_apply (x : Config (emptySet n) h t r s) :
    mergeEmpty n h t r s x = merge (emptySet n) h t r s x := by
  funext v
  change joinSpace h t r s (x.1 v,freePositions n r s x.2 v) = _
  rw [freePositions_apply,joinSpace_apply]
  rfl

/-- **If no vertex lies on the defect**, the integral over the coordinates along and normal to the
defect is the integral over the positions in the bulk. -/
theorem bulk_integral (f : Positions n (h+r) (t+s) → ℂ) :
    (∫ x, f (merge (emptySet n) h t r s x)) = ∫ x, f x := by
  simp_rw [← mergeEmpty_apply]
  exact mergeEmpty_volume.integral_comp' _

end HTProof.Graph.Defect
end
