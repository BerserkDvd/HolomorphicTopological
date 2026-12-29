module

public import HTProof.Analysis.BoxSlices
public import HTProof.Analysis.Diagonal

/-!
# Splitting off selected coordinates of two families

Layer A, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `i : Fin k → Fin n` be an
injective map. A point of `E^n` consists of its `k` selected coordinates and the remaining ones
(`join`). For two families, a point of `E^n × F^m` consists of the selected coordinates of both
families and the remaining coordinates of both families (`together`). These identifications preserve
the product measures (`join_volume`, `together_volume`).

In the application the two families are the coordinates of the vertices along and normal to the
defect, and the selected vertices are those of a subgraph.
-/

@[expose] public section
noncomputable section
namespace HTProof.SplitPositions
open MeasureTheory
open scoped Classical
variable {A B C D : Type} [MeasureSpace A] [MeasureSpace B] [MeasureSpace C] [MeasureSpace D]

/-- The identification `(A × B) × (C × D) ≃ (A × C) × (B × D)`. -/
def exchange : ((A × B) × (C × D)) ≃ᵐ ((A × C) × (B × D)) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by change Measurable (fun x : (A × B) × (C × D) => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
                         fun_prop
  measurable_invFun := by change Measurable (fun x : (A × C) × (B × D) => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
                          fun_prop

/-- The identification `(A × B) × (C × D) ≃ (A × C) × (B × D)` preserves the product measures. -/
theorem exchange_volume [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    [SigmaFinite (volume : Measure C)] [SigmaFinite (volume : Measure D)] :
    MeasurePreserving (exchange (A := A) (B := B) (C := C) (D := D)) volume volume := by
  have h₀ : MeasurePreserving (fun z : B × C × D => (z.2.1,z.1,z.2.2)) volume volume := by
    have h₁ : MeasurePreserving (Prod.swap : B × C → C × B) volume volume :=
      Measure.measurePreserving_swap
    exact volume_preserving_prodAssoc.comp
      ((h₁.prod (MeasurePreserving.id (volume : Measure D))).comp
        (volume_preserving_prodAssoc.symm _))
  exact (volume_preserving_prodAssoc.symm _).comp
    (((MeasurePreserving.id (volume : Measure A)).prod h₀).comp volume_preserving_prodAssoc)

variable {n k : ℕ} (i : Fin k → Fin n) (hi : Function.Injective i)

/-- The indices which are not selected by `i`. -/
abbrev Rest := {j : Fin n // j ∉ Set.range i}

/-- The bijection from the disjoint union of the selected and the remaining indices to all
indices. -/
def indices (hi : Function.Injective i) : Fin k ⊕ Rest i ≃ Fin n :=
  (Equiv.sumCongr (Equiv.ofInjective i hi) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun j => j ∈ Set.range i))

/-- The identification of a family with its selected coordinates and its remaining coordinates. -/
def join (hi : Function.Injective i) (E : Type) [MeasureSpace E] :
    ((Fin k → E) × (Rest i → E)) ≃ᵐ (Fin n → E) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Rest i => E)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => E) (indices i hi))

/-- The coordinate at the selected index `i a` is the coordinate `a` of the first part. -/
theorem join_left (x : (Fin k → A) × (Rest i → A)) (a : Fin k) :
    join i hi A x (i a) = x.1 a :=
  MeasurableEquiv.piCongrLeft_apply_apply (indices i hi) (β := fun _ => A)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Rest i => A)).symm x) (Sum.inl a)

/-- The splitting of a family into selected and remaining coordinates preserves the product
measures. -/
theorem join_volume [SigmaFinite (volume : Measure A)] :
    MeasurePreserving (join i hi A) volume volume :=
  (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin k ⊕ Rest i => (volume : Measure A))).trans
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n => A) (indices i hi))

variable {m l : ℕ} (j : Fin l → Fin m) (hj : Function.Injective j)

/-- The identification of a pair of families with the pair of their selected coordinates and the
pair of their remaining coordinates. -/
def together (hi : Function.Injective i) (hj : Function.Injective j)
    (E F : Type) [MeasureSpace E] [MeasureSpace F] :
    (((Fin k → E) × (Fin l → F)) × ((Rest i → E) × (Rest j → F))) ≃ᵐ
      ((Fin n → E) × (Fin m → F)) :=
  exchange.trans ((join i hi E).prodCongr (join j hj F))

/-- **The splitting of two families into selected and remaining coordinates preserves the product
measures.** -/
theorem together_volume [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)] :
    MeasurePreserving (together i j hi hj A B) volume volume :=
  ((join_volume i hi).prod (join_volume j hj)).comp exchange_volume

end HTProof.SplitPositions
end
