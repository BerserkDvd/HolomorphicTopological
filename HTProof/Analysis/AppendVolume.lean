module

public import HTProof.Analysis.SplitPositions

/-!
# Recombining two blocks of coordinates

Layer A, for U8(d). Concatenating two finite families and applying a
volume-preserving identification separately at every vertex both
preserve the product measures.
-/

@[expose] public section
noncomputable section
namespace HTProof.SplitPositions
open MeasureTheory
open scoped Classical
variable {A B U V : Type} [MeasureSpace A] [MeasureSpace B] [MeasureSpace U] [MeasureSpace V]
  {n k : ℕ}

def append (A : Type) [MeasureSpace A] (n k : ℕ) :
    ((Fin n → A) × (Fin k → A)) ≃ᵐ (Fin (n+k) → A) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => A)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => A) finSumFinEquiv)

theorem append_apply (x : Fin n → A) (y : Fin k → A) :
    append A n k (x,y) = Fin.append x y := by
  funext j
  let f := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => A)).symm (x,y)
  have he (i : Fin n ⊕ Fin k) : append A n k (x,y) (finSumFinEquiv i) = f i :=
    MeasurableEquiv.piCongrLeft_apply_apply finSumFinEquiv (β := fun _ => A) f i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  rw [he]
  cases i <;> simp [f] <;> rfl

theorem append_volume [SigmaFinite (volume : Measure A)] :
    MeasurePreserving (append A n k) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin k => A)).trans
    (volume_measurePreserving_piCongrLeft (fun _ => A) finSumFinEquiv)

def zip (n : ℕ) (f : (A × B) ≃ᵐ U) :
    ((Fin n → A) × (Fin n → B)) ≃ᵐ (Fin n → U) :=
  (MeasurableEquiv.arrowProdEquivProdArrow A B (Fin n)).symm.trans
    (MeasurableEquiv.piCongrRight (fun _ => f))

theorem zip_apply (f : (A × B) ≃ᵐ U) (x : Fin n → A) (y : Fin n → B) (i : Fin n) :
    zip n f (x,y) i = f (x i,y i) := rfl

theorem zip_volume [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    [SigmaFinite (volume : Measure U)] {f : (A × B) ≃ᵐ U}
    (hf : MeasurePreserving f volume volume) :
    MeasurePreserving (zip n f) volume volume :=
  ((volume_measurePreserving_arrowProdEquivProdArrow A B (Fin n)).symm _).trans
    (measurePreserving_pi (fun _ : Fin n => (volume : Measure (A × B)))
      (fun _ => (volume : Measure U)) (f := fun _ => f) (fun _ => hf))

end HTProof.SplitPositions
end
