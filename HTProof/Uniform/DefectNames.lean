module

public import HTProof.Fields.Solutions.MappedWallEta
public import HTProof.Uniform.DefectEta
public import HTProof.Uniform.FieldMaps

/-!
# Values on a defect with other names of the entries

Layer F, for statement M6 of `SPEC.md`, section 8, and for walls as in D13. The values of uniform couplings `g` of the
bulk and `δ` on a defect are couplings of the theory of the matrix entries. In examples this theory is given with other
names of the entries, for example as a gauge theory with a basis of the Lie algebra. Let `e` be the names of the entries
of the fields of the bulk in a theory `F`, and `e'` those of the fields on the defect in a theory `B`.

* `value_map`: if a map of the letters maps the names of the entries to other names, it maps the values to the values.
* `Names.onDefect`: the names of the entries of all letters on the defect. They define a map of the fields
  (`Names.fieldMap`), which preserves the pairings (`Names.fieldMap_preserves`).
* `defectEta_value`: in the theory `F` with the defect `B` the value of `η_(Y,∞)(g, δ)` is the vector field at the
  values of `g` and `δ`.
* `Names.wall_eta`: the vector field on the coupling of a wall, for the values of two couplings of the bulk and of one
  on the wall.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Defect Pairing.Defect.Intrinsic TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Strings.Lines (Typed sizes)
open scoped Classical

/-! ## Maps of the names -/

section Maps

variable {ι ν ν' A I : Type} {odd : ι → Bool} {q : Types ι A} {τ : I → A} {H T : ℕ} {F : PairingData ν H T}
  {F' : PairingData ν' H T} {L : LetterMap F.odd F'.odd} {e : Names q τ odd F.odd} {e' : Names q τ odd F'.odd}
  (hL : ∀ x, L.label (e.name x) = e'.name x) (hs : ∀ i, L.scale i = 1)

include hL hs

theorem block_map (j : Jet ι H) : block e' j = (block e j).map L.alg := by
  ext1 p p'
  rw [Matrix.map_apply]
  by_cases h : τ p = q.src j.1 ∧ τ p' = q.tgt j.1
  · rw [block_typed e h, block_typed e' h, LetterMap.alg_jet, hs, one_smul]
    exact congrArg (jet F'.odd · j.2) (hL ⟨(j.1, p, p'), h⟩).symm
  · rw [block_zero e h, block_zero e' h, map_zero]

variable [Fintype I] {R : Type} [Ring R] [Algebra ℂ R]

/-- **A change of the names.** If a map of the letters maps the names `e` of the entries to the names `e'`, it maps the
values to the values. -/
theorem value_map (P : Parameters R) (y : Classes odd H ⊗[ℂ] Coeff A R) :
    value F' e' P y = (L.onIn (F := F) (F' := F')).rTensor R (value F e P y) := by
  refine LinearMap.congr_fun (g := ((L.onIn (F := F) (F' := F')).rTensor R).comp (value F e P))
    (value_ext fun W c => ?_) y
  rw [LinearMap.comp_apply, value_words, value_words, LinearMap.rTensor_tmul, L.onIn_class]
  refine congrArg (fun z => F'.localClass z ⊗ₜ[ℂ] _) ?_
  rw [map_list_prod L.alg, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun w _ => ?_)
  have h : Strings.product (block e') w = L.alg.toRingHom.mapMatrix (Strings.product (block e) w) := by
    rw [Strings.product, Strings.product, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun j _ => block_map hL hs j)
  exact (congrArg Matrix.trace h).trans (map_sum L.alg _ _).symm

end Maps

/-! ## A theory with a defect in which the entries have given names -/

section Defect

variable {ι κ ν ω C I : Type} {h t r s : ℕ} {q : Types ι C} {q' : Types κ C} {τ : I → C} {G : PairingData ι (h+r) (t+s)}
  {A : PairingData κ h t} {F : PairingData ν (h+r) (t+s)} {B : PairingData ω h t}

variable (e : Names q τ G.odd F.odd) (e' : Names q' τ A.odd B.odd)

/-- **The names of the entries of the letters on the defect**, for names of the entries of the fields of the bulk and of
the fields on the defect. -/
def Names.onDefect : Names (defectTypes q q' r) τ (theory G.odd A r).odd (theory F.odd B r).odd where
  name x := Sum.map (Prod.map e.name id) e'.name (labelEntry x)
  injective := (Sum.map_injective.mpr ⟨e.injective.prodMap Function.injective_id, e'.injective⟩).comp
    labelEntry_injective
  odd_eq := by
    rintro ⟨⟨⟨i, b⟩ | i, p, p'⟩, h⟩
    · exact e.odd_eq _
    · exact e'.odd_eq _

/-- The names as a map of the fields of the theory of the matrix entries. -/
def Names.fieldMap : FieldMap (G.matrices q τ) (A.matrices q' τ) F B where
  bulk := ⟨e.name, fun _ => 1, e.odd_eq⟩
  defect := ⟨.inr ∘ e'.name, fun _ => 1, e'.odd_eq⟩

variable {e e'}

theorem Names.fieldMap_preserves (he : e.Respects) (he' : e'.Respects) : (e.fieldMap e').Preserves where
  pair := by
    have h1 (z : ℂ) : (1 : ℂ) * 1 * z = z := by rw [one_mul, one_mul]
    rintro (x | x) (y | y)
    · exact (h1 _).trans (he x y)
    · exact mul_zero _
    · exact mul_zero _
    · exact (h1 _).trans (he' x y)
  kind _ _ _ := ⟨rfl, rfl⟩

theorem Names.fieldMap_letters (x : Entry (defectTypes q q' r) τ) :
    (e.fieldMap e' : FieldMap (G.matrices q τ) (A.matrices q' τ) F B).letters.label ((Names.defect G A).name x) =
      (e.onDefect e' (r := r) (t := t) (s := s) (G := G) (A := A) (F := F) (B := B)).name x := by
  obtain ⟨⟨⟨i, b⟩ | i, p, p'⟩, h⟩ := x <;> rfl

variable [Fintype I] {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- **The values on the defect for other names** are the images of the values. -/
theorem value_onDefect (P : Parameters R) (y : Classes (theory G.odd A r).odd h ⊗[ℂ] Coeff C R) :
    value (theory F.odd B r) (e.onDefect e' (G := G) (A := A)) P y = (e.fieldMap e').onIn.rTensor R
      (value (theory (G.matrices q τ).odd (A.matrices q' τ) r) (Names.defect G A) P y) :=
  value_map (L := (e.fieldMap e' : FieldMap (G.matrices q τ) (A.matrices q' τ) F B).letters)
    Names.fieldMap_letters (by rintro (_ | _) <;> rfl) P y

/-- The values in the bulk for other names are the images of the values. -/
theorem value_bulk (P : Parameters R) (y : Classes G.odd (h+r) ⊗[ℂ] Coeff C R) :
    value F e P y = ((e.fieldMap e' : FieldMap (G.matrices q τ) (A.matrices q' τ) F B).bulk.onIn
      (F := G.matrices q τ) (F' := F)).rTensor R (value (G.matrices q τ) (Names.self G) P y) :=
  value_map (fun _ => rfl) (fun _ => rfl) P y

variable (hd : 0 < h+t) (hc : 0 < r+s) (hA : A.fields.Compatible) (hB : B.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A) (he : e.Respects) (he' : e'.Respects) {ħ : R} (hħ : P.parity ħ = ħ)

include he he' hB in
/-- **M6: the values in a theory with other names**: a theory `F` with a defect with the fields `B`, in which the
entries of the matrices have the names `e` and `e'`. -/
theorem defectEta_value (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P)
    (g' : F.SpaceAt (P.atLoop ħ hħ) (h+r+(t+s))) (hg : g'.val = value F e (P.atLoop ħ hħ) g.val)
    (δ' : FiniteCoupling F B (P.atLoop ħ hħ))
    (hδ : δ'.val = value (theory F.odd B r) (e.onDefect e') (P.atLoop ħ hħ) δ.val) :
    value (theory F.odd B r) (e.onDefect e') (P.atLoop ħ hħ) (defectEta hd hc hA hq hq' g δ).val =
      (FiniteCoupling.eta hd hc g' δ').val := by
  let M : FieldMap (G.matrices q τ) (A.matrices q' τ) F B := e.fieldMap e'
  have h1 : g' = M.bulk.space (g.ev τ ħ hħ) := Subtype.ext (hg.trans (value_bulk (e' := e') _ _))
  have h2 : δ' = M.coupling (δ.ev τ ħ hħ) := Subtype.ext (hδ.trans (value_onDefect _ _))
  rw [value_onDefect, h1, h2, FieldMap.eta_coupling (Names.fieldMap_preserves he he') (matrices_compatible q' τ hA) hB]
  exact congrArg (M.onIn.rTensor R) (congrArg Subtype.val (defectEta_ev hd hc hA hq hq' g δ τ ħ hħ))

end Defect

/-! ## Walls -/

section Wall

variable {ι κ ν ω C I : Type} {h t : ℕ} {q : Types ι C} {q' : Types κ C} {τ : I → C} {G : PairingData ι (h+0) (t+1)}
  {A : PairingData κ h t} {F : PairingData ν (h+0) (t+1)} {B : PairingData ω h t} {e : Names q τ G.odd F.odd}
  {e' : Names q' τ A.odd B.odd} [Fintype I] {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}
  (hd : 0 < h+t) (hG : G.fields.Compatible) (hF : F.fields.Compatible) (hA : A.fields.Compatible)
  (hB : B.fields.Compatible) (he : e.Respects) (he' : e'.Respects) {ħ : R} (hħ : P.parity ħ = ħ)

include hG hF hA hB he he' in
/-- **The vector field on the coupling of a wall in a theory with other names** is the image of the one for the values
of two uniform couplings of the bulk and of one on the wall. -/
theorem Names.wall_eta (g₀ g₁ : Space q G P (h+0+(t+1))) (δ : DefectSpace q q' G A P)
    (g₀' g₁' : F.SpaceAt (P.atLoop ħ hħ) (h+0+(t+1))) (h₀ : g₀'.val = value F e (P.atLoop ħ hħ) g₀.val)
    (h₁ : g₁'.val = value F e (P.atLoop ħ hħ) g₁.val) (δ' : FiniteCoupling F B (P.atLoop ħ hħ))
    (hδ : δ'.val = value (theory F.odd B 0) (e.onDefect e') (P.atLoop ħ hħ) δ.val) :
    (Wall.eta hd g₀' g₁' δ').val = (e.fieldMap e' : FieldMap (G.matrices q τ) (A.matrices q' τ) F B).onIn.rTensor R
      (Wall.eta hd (g₀.ev τ ħ hħ) (g₁.ev τ ħ hħ) (δ.ev τ ħ hħ)).val := by
  let M : FieldMap (G.matrices q τ) (A.matrices q' τ) F B := e.fieldMap e'
  have h1 : g₀' = M.bulk.space (g₀.ev τ ħ hħ) := Subtype.ext (h₀.trans (value_bulk (e' := e') _ _))
  have h2 : g₁' = M.bulk.space (g₁.ev τ ħ hħ) := Subtype.ext (h₁.trans (value_bulk (e' := e') _ _))
  have h3 : δ' = M.coupling (δ.ev τ ħ hħ) := Subtype.ext (hδ.trans (value_onDefect _ _))
  rw [h1, h2, h3]
  exact FieldMap.wall_eta (Names.fieldMap_preserves he he') (matrices_compatible q τ hG) hF
    (matrices_compatible q' τ hA) hB hd _ _ _

end Wall

end HTProof.Uniform
end
