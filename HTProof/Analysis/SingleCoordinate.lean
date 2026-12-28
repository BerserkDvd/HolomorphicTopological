module

public import HTProof.Analysis.SplitPositions

/-!
# Adjoining a single coordinate to a finite product

Layer A. An injection whose complement is one point identifies
product measure with the product of one copy and the old family.
-/

@[expose] public section
noncomputable section
namespace HTProof.SplitPositions
open MeasureTheory
open scoped Classical
variable {A I J : Type} [MeasureSpace A] [Fintype I] [Fintype J] (f : I → J) (j : J)

omit [Fintype I] [Fintype J] in
theorem extra_bijective (hi : Function.Injective f) (hr : ∀ x, x ∈ Set.range f ↔ x ≠ j) :
    Function.Bijective (Sum.elim (fun _ : Fin 1 => j) f) := by
  constructor
  · rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact ((hr _).mp ⟨b,rfl⟩ (Eq.symm h)).elim
    · exact ((hr _).mp ⟨a,rfl⟩ h).elim
    · exact congrArg Sum.inr (hi h)
  · intro x
    by_cases h : x = j
    · exact ⟨.inl 0,h.symm⟩
    · obtain ⟨i,rfl⟩ := (hr x).mpr h
      exact ⟨.inr i,rfl⟩

variable (hi : Function.Injective f) (hr : ∀ x, x ∈ Set.range f ↔ x ≠ j)

def extra (hi : Function.Injective f) (hr : ∀ x, x ∈ Set.range f ↔ x ≠ j)
    (A : Type) [MeasureSpace A] :
    (A × (I → A)) ≃ᵐ (J → A) :=
  (((MeasurableEquiv.funUnique (Fin 1) A).symm.prodCongr (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ I => A)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ => A) (Equiv.ofBijective _ (extra_bijective f j hi hr)))

omit [Fintype I] [Fintype J] in
theorem extra_eval (z : A × (I → A)) (i : Fin 1 ⊕ I) :
    extra f j hi hr A z (Sum.elim (fun _ : Fin 1 => j) f i) =
      Sum.elim (fun _ : Fin 1 => z.1) z.2 i := by
  let e := Equiv.ofBijective _ (extra_bijective f j hi hr)
  let a := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ I => A)).symm
    ((MeasurableEquiv.funUnique (Fin 1) A).symm z.1,z.2)
  change MeasurableEquiv.piCongrLeft (fun _ : J => A) e a (e i) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases i <;> rfl

omit [Fintype I] [Fintype J] in
theorem extra_root (z : A × (I → A)) : extra f j hi hr A z j = z.1 :=
  extra_eval f j hi hr z (.inl 0)

omit [Fintype I] [Fintype J] in
theorem extra_old (z : A × (I → A)) (i : I) : extra f j hi hr A z (f i) = z.2 i :=
  extra_eval f j hi hr z (.inr i)

theorem extra_volume [SigmaFinite (volume : Measure A)] :
    MeasurePreserving (extra f j hi hr A) volume volume :=
  ((((volume_preserving_funUnique (Fin 1) A).symm _).prod
    (MeasurePreserving.id (volume : Measure (I → A)))).trans
    (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin 1 ⊕ I => (volume : Measure A)))).trans
      (volume_measurePreserving_piCongrLeft (fun _ : J => A)
        (Equiv.ofBijective _ (extra_bijective f j hi hr)))

end HTProof.SplitPositions
end
