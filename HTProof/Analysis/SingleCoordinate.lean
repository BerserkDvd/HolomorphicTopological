module

public import HTProof.Analysis.SplitPositions

/-!
# Adding one coordinate to a finite family

Layer A, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `f : I → J` be an injective
map of finite sets whose image contains all elements but one, `j`. Then a point of `A^J` is the same
as its coordinate at `j` together with a point of `A^I` (`extra`), and this identification preserves
the product measures (`extra_volume`).
-/

@[expose] public section
noncomputable section
namespace HTProof.SplitPositions
open MeasureTheory
open scoped Classical
variable {A I J : Type} [MeasureSpace A] [Fintype I] [Fintype J] (f : I → J) (j : J)

omit [Fintype I] [Fintype J] in
/-- The map from the disjoint union of one point and `I` to `J` which is `j` at the point and `f` on
`I` is bijective. -/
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

/-- The identification `A × A^I ≃ A^J`: the first component is the coordinate at `j`, and the others
are the coordinates at the points `f i`. -/
def extra (hi : Function.Injective f) (hr : ∀ x, x ∈ Set.range f ↔ x ≠ j)
    (A : Type) [MeasureSpace A] :
    (A × (I → A)) ≃ᵐ (J → A) :=
  (((MeasurableEquiv.funUnique (Fin 1) A).symm.prodCongr (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ I => A)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ => A) (Equiv.ofBijective _ (extra_bijective f j hi hr)))

omit [Fintype I] [Fintype J] in
/-- The coordinates of the point of `A^J` which is given by the pair `z`: at `j` the first
component, and at `f i` the coordinate `i` of the second component. -/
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
/-- The coordinate at `j` is the first component. -/
theorem extra_root (z : A × (I → A)) : extra f j hi hr A z j = z.1 :=
  extra_eval f j hi hr z (.inl 0)

omit [Fintype I] [Fintype J] in
/-- The coordinate at `f i` is the coordinate at `i` of the second component. -/
theorem extra_old (z : A × (I → A)) (i : I) : extra f j hi hr A z (f i) = z.2 i :=
  extra_eval f j hi hr z (.inr i)

/-- **The identification `A × A^I ≃ A^J` preserves the product measures.** -/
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
