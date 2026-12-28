module

public import HTProof.Universal.Wall.LeafForms
public import HTProof.Universal.DefectCutAction

/-!
# The positions of the vertices of a graph with a leaf

Layer U, for statement D13 of `SPEC.md`. For the graph with a leaf the space of the positions of
the vertices is a product: the position of the new vertex on the wall, and the positions for the old
graph (`splitLeaf`). This decomposition preserves the volume (`splitLeaf_preserving`), also after
the position of the new vertex is measured from that of the vertex `v` (`shiftLeaf_preserving`).

The bulk vertices are numbered among themselves, and their number `Dᶜ.card` occurs in the type of
their positions. The new graph has the same bulk vertices in the same order, but for it this number
is another term. `bulkNumber` compares the two numberings.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic.WallLeaf
open Grassmann GraphDir MeasureTheory
open scoped Classical

variable {n m h t r s : ℕ} (D : Finset (Fin n))

/-- The bulk vertices of the old graph and those of the new one. -/
def bulkEquiv : ↥Dᶜ ≃ ↥(leafMarks D)ᶜ := by
  refine Equiv.ofBijective (fun w => ⟨w.val.succ, Finset.mem_compl.mpr fun h =>
    Finset.mem_compl.mp w.2 ((mem_leafMarks D w.val).mp h)⟩) ⟨fun v w h => ?_, fun ⟨w, hw⟩ => ?_⟩
  · exact Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h))
  · revert hw
    refine Fin.cases (fun hw => absurd (zero_mem D) (Finset.mem_compl.mp hw)) (fun w hw => ?_) w
    exact ⟨⟨w, Finset.mem_compl.mpr fun h =>
      Finset.mem_compl.mp hw ((mem_leafMarks D w).mpr h)⟩, rfl⟩

/-- The numbers of the bulk vertices among themselves, for the old graph and for the new one. -/
def bulkNumber : Fin Dᶜ.card ≃ Fin (leafMarks D)ᶜ.card :=
  (outerVertex D).toEquiv.trans ((bulkEquiv D).trans (outerVertex (leafMarks D)).symm.toEquiv)

theorem card_leafMarks : (leafMarks D)ᶜ.card = Dᶜ.card :=
  (Fin.equiv_iff_eq.mp ⟨bulkNumber D⟩).symm

theorem outerVertex_leaf (i : Fin Dᶜ.card) :
    (outerVertex (leafMarks D) (bulkNumber D i)).val = (outerVertex D i).val.succ :=
  congrArg Subtype.val (OrderIso.apply_symm_apply (outerVertex (leafMarks D))
    (bulkEquiv D (outerVertex D i)))

/-- The normal positions of the old vertices. -/
theorem anchorPos_leaf (x : Positions (leafMarks D)ᶜ.card r s) (w : Fin n) :
    anchorPos (leafMarks D)ᶜ.card r s x (collapse (leafMarks D) w.succ) =
      anchorPos Dᶜ.card r s (x ∘ bulkNumber D) (collapse D w) := by
  by_cases hw : w ∈ D
  · rw [(collapse_last _ _).mpr ((mem_leafMarks D w).mpr hw), (collapse_last _ _).mpr hw,
      anchorPos_last, anchorPos_last]
  · obtain ⟨i, hi⟩ := (outerVertex D).surjective ⟨w, Finset.mem_compl.mpr hw⟩
    obtain rfl : (outerVertex D i).val = w := congrArg Subtype.val hi
    rw [← outerVertex_leaf, collapse_outer, collapse_outer, anchorPos_castSucc, anchorPos_castSucc]
    rfl

/-- The position of the new vertex, and those of the old vertices. -/
def splitLeaf (h t r s : ℕ) : JointSpace (n+1) (leafMarks D)ᶜ.card h t r s ≃ᵐ
    Space h t × JointSpace n Dᶜ.card h t r s :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ => Space h t) 0).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => Space r s) (bulkNumber D).symm)).trans
      MeasurableEquiv.prodAssoc

/-- Positions with new numbers. -/
theorem renumber_apply {a b : ℕ} (e : Fin a ≃ Fin b) (x : Fin b → Space r s) :
    MeasurableEquiv.piCongrLeft (fun _ => Space r s) e.symm x = x ∘ e := funext fun j => by
  have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => Space r s) x (e j)
  rwa [Equiv.symm_apply_apply] at h

theorem splitLeaf_apply (z : JointSpace (n+1) (leafMarks D)ᶜ.card h t r s) :
    splitLeaf D h t r s z = (z.1 0, (fun w => z.1 w.succ, z.2 ∘ bulkNumber D)) :=
  Prod.ext rfl (Prod.ext rfl (renumber_apply (bulkNumber D) z.2))

theorem splitLeaf_preserving : MeasurePreserving (splitLeaf D h t r s) volume volume :=
  ((volume_preserving_piFinSuccAbove (fun _ => Space h t) 0).prod
    (volume_measurePreserving_piCongrLeft (fun _ => Space r s) (bulkNumber D).symm)).trans
      volume_preserving_prodAssoc

/-- The positions of the old vertices in the bulk. -/
theorem merge_leaf (z : JointSpace (n+1) (leafMarks D)ᶜ.card h t r s) (w : Fin n) :
    merge (leafMarks D) h t r s z w.succ = merge D h t r s (splitLeaf D h t r s z).2 w := by
  rw [splitLeaf_apply]
  change (Fin.append _ (anchorPos _ r s z.2 (collapse (leafMarks D) w.succ)).1,
    Fin.append _ (anchorPos _ r s z.2 (collapse (leafMarks D) w.succ)).2) = _
  rw [anchorPos_leaf]
  rfl

/-- A point for the graph with a leaf, without the new vertex and the new edge. -/
theorem forget_ambient (z : JointSpace (n+1) (leafMarks D)ᶜ.card h t r s) (τ : Times (m+1)) :
    forget n m h t r s (ambient (leafMarks D) (z, τ)) =
      ambient D ((splitLeaf D h t r s z).2, fun e => τ e.succ) :=
  Prod.ext (funext fun w => merge_leaf D z w) rfl

/-- The position of the vertex `v` along the wall. -/
theorem tangent_leaf (z : JointSpace (n+1) (leafMarks D)ᶜ.card h t r s) (τ : Times (m+1)) :
    (tangentPoint (ambient (leafMarks D) (z, τ))).1 = z.1 :=
  congrArg Prod.fst (tangent_ambient (leafMarks D) (z, τ))

variable (v : Fin n)

/-- The position of the new vertex relative to the vertex `v`, and the positions of the old
vertices. -/
def shiftLeaf (h t r s : ℕ) : JointSpace (n+1) (leafMarks D)ᶜ.card h t r s ≃ᵐ
    Space h t × JointSpace n Dᶜ.card h t r s :=
  (splitLeaf D h t r s).trans
    { toFun := fun p => (p.1 - p.2.1 v, p.2)
      invFun := fun p => (p.1 + p.2.1 v, p.2)
      left_inv := fun p => Prod.ext (sub_add_cancel _ _) rfl
      right_inv := fun p => Prod.ext (add_sub_cancel_right _ _) rfl
      measurable_toFun := by
        change Measurable fun p : Space h t × JointSpace n Dᶜ.card h t r s => (p.1 - p.2.1 v, p.2)
        fun_prop
      measurable_invFun := by
        change Measurable fun p : Space h t × JointSpace n Dᶜ.card h t r s => (p.1 + p.2.1 v, p.2)
        fun_prop }

theorem shiftLeaf_apply (z : JointSpace (n+1) (leafMarks D)ᶜ.card h t r s) :
    shiftLeaf D v h t r s z = (z.1 0 - z.1 v.succ, (splitLeaf D h t r s z).2) := by
  change ((splitLeaf D h t r s z).1 - (splitLeaf D h t r s z).2.1 v, (splitLeaf D h t r s z).2) = _
  rw [splitLeaf_apply]

/-- A shift of the first variable by a function of the second one preserves the volume. -/
theorem shift_preserving {A B : Type} [MeasureSpace B] [AddCommGroup A] [MeasureSpace A]
    [MeasurableSub₂ A] [MeasurableAdd A] [SFinite (volume : Measure A)]
    [SFinite (volume : Measure B)] [(volume : Measure A).IsAddRightInvariant] {f : B → A}
    (hf : Measurable f) : MeasurePreserving (fun p : A × B => (p.1 - f p.2, p.2)) := by
  have h1 : MeasurePreserving (fun p : B × A => (p.1, p.2 - f p.1)) (volume.prod volume)
      (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun z y => y - f z) (by fun_prop)
      (.of_forall fun z => (measurePreserving_sub_right volume (f z)).map_eq)
  exact (Measure.measurePreserving_swap (μ := (volume : Measure B))
    (ν := (volume : Measure A))).comp (h1.comp (Measure.measurePreserving_swap
      (μ := (volume : Measure A)) (ν := (volume : Measure B))))

theorem shiftLeaf_preserving : MeasurePreserving (shiftLeaf D v h t r s) volume volume := by
  have : SFinite (volume : Measure (JointSpace n Dᶜ.card h t r s)) := Measure.prod.instSFinite
  have h1 := (shift_preserving (A := Space h t) (B := JointSpace n Dᶜ.card h t r s)
    (f := fun z => z.1 v) (by fun_prop)).comp (splitLeaf_preserving D)
  refine h1.congr (shiftLeaf D v h t r s).measurable (.of_forall fun z => ?_)
  rw [shiftLeaf_apply, Function.comp_apply, splitLeaf_apply]

end HTProof.Graph.Defect.Intrinsic.WallLeaf
end
