module

public import HTProof.Analysis.SplitPositions

/-!
# Linearity of the position splitting

Layer A, for U8(d). The same volume-preserving rearrangement used for
Fubini acts on derivatives as a continuous linear map.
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
theorem join_right (x : (Fin k → A) × (Rest i → A)) (a : Rest i) :
    join i hi A x a.val = x.2 a :=
  MeasurableEquiv.piCongrLeft_apply_apply (indices i hi) (β := fun _ => A)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Rest i => A)).symm x) (Sum.inr a)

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

theorem rejoin_apply (x : ((Fin k → A) × (Fin l → B)) × ((Rest i → A) × (Rest j → B))) :
    rejoin i hi j hj x = together i j hi hj A B x := rfl

end HTProof.SplitPositions
end
