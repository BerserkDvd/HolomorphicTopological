module

public import HTProof.Analysis.SplitPositions

/-!
# Concatenated and paired families of coordinates

Layer A, for statement U8(d) of `SPEC.md` with a defect (section 7). Two identifications of product
spaces preserve the product measures:

* the concatenation `A^n × A^k ≃ A^(n+k)` of two families (`append`, `append_volume`),
* the map `A^n × B^n ≃ U^n` which applies a map `A × B ≃ U` at every index, if this map preserves
  the measures (`zip`, `zip_volume`).

With the first map a point of the bulk is put together from its coordinates along and normal to the
defect, and with the second map this is done for all vertices.
-/

@[expose] public section
noncomputable section
namespace HTProof.SplitPositions
open MeasureTheory
open scoped Classical
variable {A B U V : Type} [MeasureSpace A] [MeasureSpace B] [MeasureSpace U] [MeasureSpace V]
  {n k : ℕ}

/-- The concatenation `(x, y) ↦ (x_1, …, x_n, y_1, …, y_k)` of two families of elements of `A`, as
an equivalence of measurable spaces. -/
def append (A : Type) [MeasureSpace A] (n k : ℕ) :
    ((Fin n → A) × (Fin k → A)) ≃ᵐ (Fin (n+k) → A) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => A)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => A) finSumFinEquiv)

/-- The value of `append` is the concatenated family `Fin.append x y`. -/
theorem append_apply (x : Fin n → A) (y : Fin k → A) :
    append A n k (x,y) = Fin.append x y := by
  funext j
  let f := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => A)).symm (x,y)
  have he (i : Fin n ⊕ Fin k) : append A n k (x,y) (finSumFinEquiv i) = f i :=
    MeasurableEquiv.piCongrLeft_apply_apply finSumFinEquiv (β := fun _ => A) f i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  rw [he]
  cases i <;> simp [f] <;> rfl

/-- **The concatenation of two families preserves the product measure.** -/
theorem append_volume [SigmaFinite (volume : Measure A)] :
    MeasurePreserving (append A n k) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin k => A)).trans
    (volume_measurePreserving_piCongrLeft (fun _ => A) finSumFinEquiv)

/-- The map `(x, y) ↦ (f (x_i, y_i))_i` of pairs of families of the length `n`, for an equivalence
`f : A × B ≃ U`. -/
def zip (n : ℕ) (f : (A × B) ≃ᵐ U) :
    ((Fin n → A) × (Fin n → B)) ≃ᵐ (Fin n → U) :=
  (MeasurableEquiv.arrowProdEquivProdArrow A B (Fin n)).symm.trans
    (MeasurableEquiv.piCongrRight (fun _ => f))

/-- The value of `zip` at the index `i`. -/
theorem zip_apply (f : (A × B) ≃ᵐ U) (x : Fin n → A) (y : Fin n → B) (i : Fin n) :
    zip n f (x,y) i = f (x i,y i) := rfl

/-- **If `f` preserves the measures, so does the map `zip n f` of the families.** -/
theorem zip_volume [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    [SigmaFinite (volume : Measure U)] {f : (A × B) ≃ᵐ U}
    (hf : MeasurePreserving f volume volume) :
    MeasurePreserving (zip n f) volume volume :=
  ((volume_measurePreserving_arrowProdEquivProdArrow A B (Fin n)).symm _).trans
    (measurePreserving_pi (fun _ : Fin n => (volume : Measure (A × B)))
      (fun _ => (volume : Measure U)) (f := fun _ => f) (fun _ => hf))

end HTProof.SplitPositions
end
