module

public import HTProof.Analysis.SplitPositions

/-!
# Splitting off selected positions, as a linear map

Layer A, for statement U8(d) of `SPEC.md` with a defect (section 7). In `SplitPositions.lean` the
coordinates of two families of vectors are divided into selected and remaining ones. Here these maps
are continuous and linear: `assemble` for one family and `rejoin` for two. So the derivative of a
function of all positions can be computed in the divided coordinates.
-/

@[expose] public section
noncomputable section
namespace HTProof.SplitPositions
open MeasureTheory
open scoped Classical
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasureSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasureSpace B] {n m k l : ℕ} (i : Fin k → Fin n) (hi : Function.Injective i)
  (j : Fin l → Fin m) (hj : Function.Injective j)

omit [FiniteDimensional ℝ A] [NormedSpace ℝ A] [NormedAddCommGroup A] in
/-- The coordinate of the joined family at an index `a` which is not selected is the coordinate of
the second part. -/
theorem join_right (x : (Fin k → A) × (Rest i → A)) (a : Rest i) :
    join i hi A x a.val = x.2 a :=
  MeasurableEquiv.piCongrLeft_apply_apply (indices i hi) (β := fun _ => A)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Rest i => A)).symm x) (Sum.inr a)

/-- The map `join`, which puts together the selected and the remaining coordinates of a family, as a
continuous linear map. -/
def assemble (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasureSpace A] :
    ((Fin k → A) × (Rest i → A)) →L[ℝ] (Fin n → A) :=
  LinearMap.toContinuousLinearMap {
    toFun := join i hi A
    map_add' := by
      intro x y
      funext a
      obtain ⟨b,rfl⟩ := (indices i hi).surjective a
      cases b with
      | inl b => change join i hi A (x+y) (i b) = join i hi A x (i b) + join i hi A y (i b)
                 rw [join_left,join_left,join_left]; rfl
      | inr b => change join i hi A (x+y) b.val = join i hi A x b.val + join i hi A y b.val
                 rw [join_right,join_right,join_right]; rfl
    map_smul' := by
      intro c x
      funext a
      obtain ⟨b,rfl⟩ := (indices i hi).surjective a
      cases b with
      | inl b => change join i hi A (c • x) (i b) = c • join i hi A x (i b)
                 rw [join_left,join_left]; rfl
      | inr b => change join i hi A (c • x) b.val = c • join i hi A x b.val
                 rw [join_right,join_right]; rfl }

/-- The map `together` for two families as a continuous linear map. -/
def rejoin :
    (((Fin k → A) × (Fin l → B)) × ((Rest i → A) × (Rest j → B))) →L[ℝ]
      ((Fin n → A) × (Fin m → B)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (assemble i hi A (x.1.1,x.2.1),assemble j hj B (x.1.2,x.2.2))
    map_add' := by
      intro x y
      apply Prod.ext
      · exact map_add (assemble i hi A) (x.1.1,x.2.1) (y.1.1,y.2.1)
      · exact map_add (assemble j hj B) (x.1.2,x.2.2) (y.1.2,y.2.2)
    map_smul' := by
      intro c x
      apply Prod.ext
      · exact map_smul (assemble i hi A) c (x.1.1,x.2.1)
      · exact map_smul (assemble j hj B) c (x.1.2,x.2.2) }

/-- The linear map `rejoin` is the map `together` of measure spaces. -/
theorem rejoin_apply (x : ((Fin k → A) × (Fin l → B)) × ((Rest i → A) × (Rest j → B))) :
    rejoin i hi j hj x = together i j hi hj A B x := rfl

end HTProof.SplitPositions
end
