module

public import HTProof.Analysis.BoxSlices
public import HTProof.Analysis.Diagonal

/-!
# Factoring a product of two indexed measures

Layer A. Select coordinates independently in two finite families,
then put the selected coordinates first. The reordering preserves volume.
-/

@[expose] public section
noncomputable section
namespace HTProof.SplitPositions
open MeasureTheory
open scoped Classical
variable {A B C D : Type} [MeasureSpace A] [MeasureSpace B] [MeasureSpace C] [MeasureSpace D]

def exchange : ((A × B) × (C × D)) ≃ᵐ ((A × C) × (B × D)) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by change Measurable (fun x : (A × B) × (C × D) => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
                         fun_prop
  measurable_invFun := by change Measurable (fun x : (A × C) × (B × D) => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
                          fun_prop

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

abbrev Rest := {j : Fin n // j ∉ Set.range i}

def indices (hi : Function.Injective i) : Fin k ⊕ Rest i ≃ Fin n :=
  (Equiv.sumCongr (Equiv.ofInjective i hi) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun j => j ∈ Set.range i))

def join (hi : Function.Injective i) (E : Type) [MeasureSpace E] :
    ((Fin k → E) × (Rest i → E)) ≃ᵐ (Fin n → E) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Rest i => E)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => E) (indices i hi))

theorem join_left (x : (Fin k → A) × (Rest i → A)) (a : Fin k) :
    join i hi A x (i a) = x.1 a :=
  MeasurableEquiv.piCongrLeft_apply_apply (indices i hi) (β := fun _ => A)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Rest i => A)).symm x) (Sum.inl a)

theorem join_volume [SigmaFinite (volume : Measure A)] :
    MeasurePreserving (join i hi A) volume volume :=
  (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin k ⊕ Rest i => (volume : Measure A))).trans
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n => A) (indices i hi))

variable {m l : ℕ} (j : Fin l → Fin m) (hj : Function.Injective j)

def together (hi : Function.Injective i) (hj : Function.Injective j)
    (E F : Type) [MeasureSpace E] [MeasureSpace F] :
    (((Fin k → E) × (Fin l → F)) × ((Rest i → E) × (Rest j → F))) ≃ᵐ
      ((Fin n → E) × (Fin m → F)) :=
  exchange.trans ((join i hi E).prodCongr (join j hj F))

theorem together_volume [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)] :
    MeasurePreserving (together i j hi hj A B) volume volume :=
  ((join_volume i hi).prod (join_volume j hj)).comp exchange_volume

end HTProof.SplitPositions
end
