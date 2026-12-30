module

public import HTProof.Uniform.MesonDefectEta
public import HTProof.Uniform.SuperDefectEta
public import HTProof.Uniform.SuperMesons

/-!
# Supermatrices and mesons on a defect

Layer D, statements M7 and M9 of `SPEC.md`, section 8, together, with one defect. As in `SuperMesons.lean` let the type
`f` of which there is exactly one index be not divided. Then the map `S`, which replaces every word by its supertrace,
maps the uniform couplings with mesons on the defect to those for the blocks (`MesonDefectSpace.super`), and it commutes
with the vector field (`mesonDefectEta_super`). So a pair of uniform couplings with mesons, at which both vector fields
are zero, gives theories with a defect for supermatrices of all sizes, with fundamental fields
(`mesonDefectSolution_super`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Defect Pairing.Defect.Intrinsic TensorProduct
open Strings.Lines (sizes)

variable {ι κ C B R : Type} [Fintype B] [Ring R] [Algebra ℂ R] {h t r s : ℕ} {q : Types ι C} {q' : Types κ C}
  {ρ : B → C} {ϖ : B → Bool} {f : C} {f' : B} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {P : Parameters R} (hf : OneOver ρ ϖ f f')

/-- **The uniform coupling `S(δ)`** with mesons on the defect for the theory of the blocks, for a uniform coupling `δ`
with mesons on the defect. -/
def MesonDefectSpace.super (δ : MesonDefectSpace q q' f G A P) :
    MesonDefectSpace (superTypes q ρ) (superTypes q' ρ) f' (G.supermatrices q ρ ϖ) (A.supermatrices q' ρ ϖ) P :=
  ⟨superMap R (SuperNames.defect ϖ G A) δ.val, superMap_mesons _ hf defect_isLeft δ.2⟩

/-- The image under `S` of an interaction on the defect with mesons with coefficients in the ideal. -/
def MesonSpace.superDefect {d : ℕ} (z : MesonSpace (defectTypes q q' r) f (theory G.odd A r) P d) :
    MesonSpace (defectTypes (superTypes q ρ) (superTypes q' ρ) r) f'
      (theory (G.supermatrices q ρ ϖ).odd (A.supermatrices q' ρ ϖ) r) P d :=
  ⟨superMap R (SuperNames.defect ϖ G A) z.val, superMap_mesons _ hf (fun _ h => h) z.2⟩

/-- The maps `S` and `Φ` on the uniform couplings of the defect. -/
theorem DefectSpace.mesons_super (δ : DefectSpace q q' G A P) :
    (δ.mesons f).super hf = (δ.super ρ ϖ).mesons f' := Subtype.ext (superMap_toMesons _ hf δ.2)

/-- The maps `S` and `Φ` on the interactions on the defect with coefficients in the ideal. -/
theorem Space.mesons_superDefect {d : ℕ} (z : Space (defectTypes q q' r) (theory G.odd A r) P d) :
    (z.mesons f).superDefect hf = (z.superDefect ρ ϖ).mesons f' := Subtype.ext (superMap_toMesons _ hf z.2)

variable (hd : 0 < h+t) (hc : 0 < r+s) (hA : A.fields.Compatible) (hq : Opposite q G) (hq' : Opposite q' A)

/-- **M7 and M9 with a defect: the vector field for supermatrices and mesons.** The vector field `η^f_(Y,∞)` of the
theory of the blocks at `(S(g), S(δ))` is `S(η^f_(Y,∞)(g, δ))`. -/
theorem mesonDefectEta_super (g : MesonSpace q f G P (h+r+(t+s))) (δ : MesonDefectSpace q q' f G A P) :
    mesonDefectEta hd hc (super_compatible ϖ hA) (super_opposite ϖ) (super_opposite ϖ) (g.super hf) (δ.super hf) =
      (mesonDefectEta hd hc hA hq hq' g δ).superDefect hf := by
  rw [← g.lift_mesons, ← δ.lift_mesons, Space.mesons_super, DefectSpace.mesons_super, mesonDefectEta_mesons,
    defectEta_super ρ ϖ hd hc hA hq hq', mesonDefectEta_mesons, Space.mesons_superDefect]

variable (hG : G.fields.Compatible)

/-- **M7 and M9: theories with a defect, with fundamental fields and supermatrices of all sizes.** Let `g` and `δ` be
uniform couplings with mesons of the bulk and on the defect at which both vector fields are zero. Then the values of
`S(g)` and `S(δ)` are a theory with a defect for all finite sets of indices with one index of the type of the flavours,
whose other types are even or odd, and for all even `ħ`. -/
theorem mesonDefectSolution_super {g : MesonSpace q f G P (h+r+(t+s))} {δ : MesonDefectSpace q q' f G A P}
    (h1 : mesonEta (Defect.dim_pos hc) hG hq g = 0) (h2 : mesonDefectEta hd hc hA hq hq' g δ = 0) {I : Type}
    [Fintype I] (τ : I → B) (hτ : sizes τ f' = 1) (ħ : R) (he : P.parity ħ = ħ) :
    Defect.Solution ((G.supermatrices q ρ ϖ).matrices (superTypes q ρ) τ)
      ((A.supermatrices q' ρ ϖ).matrices (superTypes q' ρ) τ) hd hc
        (matrices_compatible (superTypes q ρ) τ (super_compatible ϖ hG)) (P.atLoop ħ he) ((g.super hf).ev τ ħ he)
          ((δ.super hf).ev τ ħ he) := by
  refine (mesonDefectSolution_iff hd hc (super_compatible ϖ hA) (super_opposite ϖ) (super_opposite ϖ)
    (super_compatible ϖ hG) (g.super hf) (δ.super hf)).mp ⟨?_, ?_⟩ I τ ħ he hτ
  · rw [mesonEta_super hf _ hG hq, h1]
    exact Subtype.ext (map_zero _)
  · rw [mesonDefectEta_super hf hd hc hA hq hq', h2]
    exact Subtype.ext (map_zero _)

end HTProof.Uniform
end
