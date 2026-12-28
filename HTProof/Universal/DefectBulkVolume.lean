module

public import HTProof.Analysis.AppendVolume
public import HTProof.Universal.DefectInducedLimit

/-!
# Ordinary volume in the absence of marks

Section 7, U8(d). The restricted integral of an unmarked induced graph
uses the original bulk measure, including the ordered normal coordinates.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory SplitPositions
open scoped Classical

variable {n h t r s : ℕ}

def joinSpace (h t r s : ℕ) :
    (Space h t × Space r s) ≃ᵐ Space (h+r) (t+s) :=
  SplitPositions.exchange.trans ((SplitPositions.append ℂ h r).prodCongr (SplitPositions.append ℝ t s))

theorem joinSpace_volume : MeasurePreserving (joinSpace h t r s) volume volume :=
  (append_volume.prod append_volume).comp exchange_volume

theorem joinSpace_apply (x : Space h t) (y : Space r s) :
    joinSpace h t r s (x,y) = (Fin.append x.1 y.1,Fin.append x.2 y.2) :=
  Prod.ext (append_apply x.1 y.1) (append_apply x.2 y.2)

abbrev emptySet (n : ℕ) : Finset (Fin n) := ∅

def freeEquiv (n : ℕ) : Fin (emptySet n)ᶜ.card ≃ Fin n :=
  (outerVertex (emptySet n)).toEquiv.trans
    (Equiv.subtypeUnivEquiv (fun i => by simp [emptySet]))

def freePositions (n r s : ℕ) :
    Positions (emptySet n)ᶜ.card r s ≃ᵐ Positions n r s :=
  MeasurableEquiv.piCongrLeft (fun _ => Space r s) (freeEquiv n)

theorem freePositions_apply (y : Positions (emptySet n)ᶜ.card r s) (v : Fin n) :
    freePositions n r s y v = anchorPos _ r s y (collapse (emptySet n) v) := by
  obtain ⟨i,rfl⟩ := (freeEquiv n).surjective v
  have he : freePositions n r s y (freeEquiv n i) = y i :=
    MeasurableEquiv.piCongrLeft_apply_apply _ (β := fun _ => Space r s) y i
  rw [he,show freeEquiv n i = (outerVertex (emptySet n) i).val from rfl,
    collapse_outer,anchorPos_castSucc]

def mergeEmpty (n h t r s : ℕ) :
    Config (emptySet n) h t r s ≃ᵐ Positions n (h+r) (t+s) :=
  ((MeasurableEquiv.refl _).prodCongr (freePositions n r s)).trans
    (SplitPositions.zip n (joinSpace h t r s))

theorem mergeEmpty_volume : MeasurePreserving (mergeEmpty n h t r s) volume volume :=
  ((MeasurePreserving.id (volume : Measure (Positions n h t))).prod
    (volume_measurePreserving_piCongrLeft (fun _ => Space r s) (freeEquiv n))).trans
      (zip_volume joinSpace_volume)

theorem mergeEmpty_apply (x : Config (emptySet n) h t r s) :
    mergeEmpty n h t r s x = merge (emptySet n) h t r s x := by
  funext v
  change joinSpace h t r s (x.1 v,freePositions n r s x.2 v) = _
  rw [freePositions_apply,joinSpace_apply]
  rfl

theorem bulk_integral (f : Positions n (h+r) (t+s) → ℂ) :
    (∫ x, f (merge (emptySet n) h t r s x)) = ∫ x, f x := by
  simp_rw [← mergeEmpty_apply]
  exact mergeEmpty_volume.integral_comp' _

end HTProof.Graph.Defect
end
