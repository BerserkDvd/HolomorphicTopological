module

public import HTProof.Analysis.SplitPositions
public import HTProof.Universal.DefectLine

/-!
# Inner positions and spectator positions

Section 7, U8(d). Take every tangent coordinate on C and exactly the
free normal coordinates on C. This decomposition preserves volume and
commutes with the inclusion of the defect into the bulk.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open SplitPositions MeasureTheory
open scoped Classical
variable {n m h t r s : ℕ} (D C : Finset (Fin n))

def takeVertex (C : Finset (Fin n)) (i : Fin C.card) := (innerVertex C i).val

theorem takeVertex_inj : Function.Injective (takeVertex C) :=
  Subtype.val_injective.comp (innerVertex C).injective

theorem free_mem (i : Fin (innerMarks D C)ᶜ.card) :
    takeVertex C (outerVertex (innerMarks D C) i) ∈ Dᶜ := by
  apply Finset.mem_compl.mpr
  intro h
  exact Finset.mem_compl.mp (outerVertex (innerMarks D C) i).prop
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

def takeFree (i : Fin (innerMarks D C)ᶜ.card) : Fin Dᶜ.card :=
  (outerVertex D).symm ⟨_,free_mem D C i⟩

theorem takeFree_inj : Function.Injective (takeFree D C) := by
  intro i j he
  exact (outerVertex (innerMarks D C)).injective (Subtype.ext
    (takeVertex_inj C (congrArg (fun v : ↥Dᶜ => v.val) ((outerVertex D).symm.injective he))))

abbrev Inside (h t r s : ℕ) := JointSpace C.card (innerMarks D C)ᶜ.card h t r s

abbrev Spectators (h t r s : ℕ) :=
  (Rest (takeVertex C) → Space h t) × (Rest (takeFree D C) → Space r s)

def combine (h t r s : ℕ) :
    (Inside D C h t r s × Spectators D C h t r s) ≃ᵐ JointSpace n Dᶜ.card h t r s :=
  together _ _ (takeVertex_inj C) (takeFree_inj D C) (Space h t) (Space r s)

theorem combine_volume : MeasurePreserving (combine D C h t r s) volume volume :=
  together_volume (A := Space h t) (B := Space r s) (takeVertex C) (takeVertex_inj C) (takeFree D C) (takeFree_inj D C)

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

theorem merge_combine (x : Inside D C h t r s) (w : Spectators D C h t r s) (i : Fin C.card) :
    merge D h t r s (combine D C h t r s (x,w)) (innerVertex C i) =
      merge (innerMarks D C) h t r s x i := by
  have he : (combine D C h t r s (x,w)).1 (innerVertex C i) = x.1 i :=
    join_left _ (takeVertex_inj C) (x.1,w.1) i
  let glue := fun v : Space h t => fun p : Space r s =>
    (Fin.append v.1 p.1, Fin.append v.2 p.2)
  exact congrArg₂ glue he (normal_combine D C x w i)

theorem combine_subpoint (G : Graph n m) (x : Inside D C h t r s) (w : Spectators D C h t r s)
    (τ : Times m) :
    subpoint G C (ambient D (combine D C h t r s (x,w),τ)) =
      ambient (innerMarks D C) (x,fun i => τ (G.innerEdge C i)) :=
  Prod.ext (funext (merge_combine D C x w)) rfl

private theorem rest_finite {k : ℕ} (i : Fin k → Fin n) :
    SigmaFinite (volume : Measure (Rest i → Space h t)) :=
  Measure.pi.sigmaFinite (fun _ : Rest i => (volume : Measure (Space h t)))

private theorem prod_finite {A B : Type} [MeasureSpace A] [MeasureSpace B]
    (_ha : SigmaFinite (volume : Measure A)) (_hb : SigmaFinite (volume : Measure B)) :
    SFinite (volume : Measure (A × B)) := inferInstance

theorem position_fubini {f : JointSpace n Dᶜ.card h t r s → ℂ} (hf : Integrable f) :
    (∫ z, f z) = ∫ x, ∫ w, f (combine D C h t r s (x,w)) := by
  have hσ : SFinite (volume : Measure (Spectators D C h t r s)) :=
    prod_finite (rest_finite (takeVertex C)) (rest_finite (takeFree D C))
  have hι : SFinite (volume : Measure (Inside D C h t r s)) :=
    prod_finite (Measure.pi.sigmaFinite (fun _ : Fin C.card => (volume : Measure (Space h t))))
      (Measure.pi.sigmaFinite (fun _ : Fin (innerMarks D C)ᶜ.card => (volume : Measure (Space r s))))
  have hm := combine_volume (h := h) (t := t) (r := r) (s := s) D C
  rw [← hm.integral_comp' f]
  exact integral_prod (μ := (volume : Measure (Inside D C h t r s)))
    (ν := (volume : Measure (Spectators D C h t r s))) (fun z : Inside D C h t r s × Spectators D C h t r s =>
    f (combine D C h t r s z)) (hm.integrable_comp_of_integrable hf)

end HTProof.Graph.Defect
end
