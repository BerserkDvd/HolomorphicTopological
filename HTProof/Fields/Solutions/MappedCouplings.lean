module

public import HTProof.Fields.FiniteCouplingValues
public import HTProof.Fields.Solutions.MappedGraphs

/-!
# Maps of the fields and the vector fields of a theory with a defect

Layer F, for statement D21 of `SPEC.md`. Let `M` be a map of the fields of a theory with a
defect of any codimension to those of another theory with a defect, which preserves the pairings
(`FieldMap.Preserves`). It maps the couplings in the bulk and on the defect (`FieldMap.coupling`).

* `FieldMap.bulkEta_space`, `FieldMap.eta_coupling`: the vector fields in the bulk and on the defect
  for the images of the couplings are the images of the vector fields.
* `FieldMap.bulkEta_zero`, `FieldMap.eta_zero`: so `M` maps a solution to a solution.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul Operator.PairingData
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

namespace Defect.Intrinsic.FieldMap

variable {ι ι' κ κ' : Type} {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {G' : PairingData ι' (h+r) (t+s)} {A' : PairingData κ' h t} (M : FieldMap G A G' A')

/-- The map of the interactions on the defect. -/
abbrev onIn : Local G.odd A r →ₗ[ℂ] Local G'.odd A' r :=
  M.letters.onIn (F := theory G.odd A r) (F' := theory G'.odd A' r)

/-- The images of the words of a coupling on the defect present its image. -/
theorem presents_family {y : Family (Label ι κ r) h R} {δ : Local G.odd A r ⊗[ℂ] R}
    (hy : Presents G A P y δ) :
    Presents G' A' P (M.letters.family y) (M.onIn.rTensor R δ) where
  homogeneous := M.letters.family_homogeneous hy.homogeneous
  small k := (hy.small k).imp (fun h0 => (P.ideal.restrictScalars ℂ).smul_mem _ h0) fun h0 j => by
    obtain ⟨c, hc⟩ := Sum.isLeft_iff.mp (h0 j)
    change (M.letters.label ((y.word k).label j)).isLeft
    rw [hc]
    rfl
  value_eq := (M.letters.family_value y).trans (congrArg _ hy.value_eq)

/-- **The image of a coupling on the defect.** -/
def coupling (δ : FiniteCoupling G A P) : FiniteCoupling G' A' P :=
  ⟨M.onIn.rTensor R δ.val, let ⟨_, hy⟩ := δ.prop; ⟨_, M.presents_family hy⟩⟩

variable {M} (hM : M.Preserves) (hG : G.fields.Compatible) (hG' : G'.fields.Compatible)
  (hA : A.fields.Compatible) (hA' : A'.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)

include hM

/-- **The vector field of the bulk** for the image of a coupling is the image of the vector
field. -/
theorem bulkEta_space (g : G.SpaceAt P (h+r+(t+s))) :
    bulkEta hG' (dim_pos hc) (M.bulk.space g) = M.bulk.space (bulkEta hG (dim_pos hc) g) :=
  Subtype.ext (LetterMap.eta_space hM.bulk (dim_pos hc) hG hG' _ g)

include hA hA' in
/-- **The vector field on the coupling of the defect** for the images of the couplings is the image
of the vector field. -/
theorem eta_coupling (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P) :
    (FiniteCoupling.eta hd hc (M.bulk.space g) (M.coupling δ)).val =
      M.onIn.rTensor R (FiniteCoupling.eta hd hc g δ).val := by
  obtain ⟨B⟩ := Defect.presentation_exists G P _ g
  obtain ⟨y, hy⟩ := δ.prop
  let b := Family.ofPresentation B
  let B' : Defect.Presentation G' P (h+r+(t+s)) (M.bulk.space g) :=
    Family.presentation (f := M.bulk.family b)
      (M.bulk.family_homogeneous (Family.homogeneous_presentation B))
      (M.bulk.family_small (Family.small_presentation B))
      ((M.bulk.family_value b).trans (congrArg _ B.presents))
  refine (FiniteCoupling.eta_eq hA' hd hc B' (M.presents_family hy)
    (le_max_right (Finite.vertexBound P b) _)).trans ((finite_eta b y hM P.hbar hd hc _).trans ?_)
  exact congrArg (M.onIn.rTensor R) (FiniteCoupling.eta_eq hA hd hc B hy (le_max_left _ _)).symm

section Solution

variable {g : G.SpaceAt P (h+r+(t+s))} {δ : FiniteCoupling G A P}

/-- The image of a solution in the bulk is a solution. -/
theorem bulkEta_zero (hg : bulkEta hG (dim_pos hc) g = 0) :
    bulkEta hG' (dim_pos hc) (M.bulk.space g) = 0 :=
  (bulkEta_space hM hG hG' hc g).trans (Subtype.ext (by
    rw [hg]; exact map_zero (LinearMap.rTensor R _)))

include hA hA' in
/-- The image of a solution on the defect is a solution. -/
theorem eta_zero (hδ : FiniteCoupling.eta hd hc g δ = 0) :
    FiniteCoupling.eta hd hc (M.bulk.space g) (M.coupling δ) = 0 :=
  Subtype.ext ((eta_coupling hM hA hA' hd hc g δ).trans (by
    rw [hδ]; exact map_zero (LinearMap.rTensor R _)))

end Solution

end Defect.Intrinsic.FieldMap

end HTProof.Pairing
end
