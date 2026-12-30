module

public import HTProof.Uniform.SingletDefectEta
public import HTProof.Uniform.SuperDefectEta
public import HTProof.Uniform.SuperSinglets

/-!
# Supermatrices and fields without indices on a defect

Layer D, statements M7 and M8 of `SPEC.md`, section 8, together, with one defect. As in `SuperSinglets.lean` let the
type `o` of the fields without indices be not divided. Then the map `S`, which replaces every word by its supertrace,
maps the uniform couplings with singlets on the defect to those for the blocks (`SingletDefectSpace.super`), and it
commutes with the vector field at `ν_o = 1` (`singletDefectEta_super`). So a pair of uniform couplings with singlets, at
which both vector fields are zero, gives theories with a defect for supermatrices of all sizes
(`singletDefectSolution_super`). For example the fields of the bulk have no indices, and those of the defect are
matrices of `𝔤𝔩(N|M)`, for a stack of `N` branes and `M` branes of the opposite kind.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Defect Pairing.Defect.Intrinsic TensorProduct
open Strings.Lines (sizes)

variable {ι κ C B R : Type} [Fintype B] [Ring R] [Algebra ℂ R] {h t r s : ℕ} {q : Types ι C} {q' : Types κ C}
  {ρ : B → C} {ϖ : B → Bool} {o : C} {o' : B} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {P : Parameters R} (ho : OneOver ρ ϖ o o')

/-- **The uniform coupling `S(δ)`** with singlets on the defect for the theory of the blocks, for a uniform coupling `δ`
with singlets on the defect. -/
def SingletDefectSpace.super (δ : SingletDefectSpace q q' o G A P) :
    SingletDefectSpace (superTypes q ρ) (superTypes q' ρ) o' (G.supermatrices q ρ ϖ) (A.supermatrices q' ρ ϖ) P :=
  ⟨superMap R (SuperNames.defect ϖ G A) δ.val, superMap_singlets _ ho defect_isLeft δ.2⟩

/-- The image under `S` of an interaction with singlets on the defect with coefficients in the ideal. -/
def SingletSpace.superDefect {d : ℕ} (z : SingletSpace (defectTypes q q' r) o (theory G.odd A r) P d) :
    SingletSpace (defectTypes (superTypes q ρ) (superTypes q' ρ) r) o'
      (theory (G.supermatrices q ρ ϖ).odd (A.supermatrices q' ρ ϖ) r) P d :=
  ⟨superMap R (SuperNames.defect ϖ G A) z.val, superMap_singlets _ ho (fun _ h => h) z.2⟩

variable (hd : 0 < h+t) (hc : 0 < r+s) (hA : A.fields.Compatible) (hq : Opposite q G) (hq' : Opposite q' A)
  (hs : SingletType q o) (hs' : SingletType q' o)

/-- **M7 and M8 with a defect: the vector field for supermatrices and singlets.** The vector field `η^o_(Y,∞)` of the
theory of the blocks at `(S(g), S(δ))` is `S(η^o_(Y,∞)(g, δ))`. -/
theorem singletDefectEta_super (g : SingletSpace q o G P (h+r+(t+s))) (δ : SingletDefectSpace q q' o G A P) :
    singletDefectEta hd hc (super_compatible ϖ hA) (super_opposite ϖ) (super_opposite ϖ) (super_singletType ho hs)
      (super_singletType ho hs') (g.super ho) (δ.super ho) =
        (singletDefectEta hd hc hA hq hq' hs hs' g δ).superDefect ho := by
  refine Subtype.ext ?_
  have h1 : (defectEta hd hc (super_compatible ϖ hA) (super_opposite ϖ) (super_opposite ϖ) (g.super ho).toSpace
      (δ.super ho).toSpace).val =
        superMap R (SuperNames.defect ϖ G A) (defectEta hd hc hA hq hq' g.toSpace δ.toSpace).val :=
    congrArg Subtype.val (defectEta_super ρ ϖ hd hc hA hq hq' g.toSpace δ.toSpace)
  exact (congrArg (mapAtOne o') h1).trans (mapAtOne_superMap _ ho _)

variable (hG : G.fields.Compatible)

/-- **M7 and M8: theories with a defect, with singlets and supermatrices of all sizes.** Let `g` and `δ` be uniform
couplings with singlets of the bulk and on the defect at which both vector fields are zero. Then the values of `S(g)`
and `S(δ)` are a theory with a defect for all finite sets of indices with one index of the type of the singlets, whose
other types are even or odd, and for all even `κ`. -/
theorem singletDefectSolution_super {g : SingletSpace q o G P (h+r+(t+s))} {δ : SingletDefectSpace q q' o G A P}
    (h1 : singletEta (Defect.dim_pos hc) hG hq hs g = 0) (h2 : singletDefectEta hd hc hA hq hq' hs hs' g δ = 0)
    {I : Type} [Fintype I] (τ : I → B) (hτ : sizes τ o' = 1) (κ : R) (hκ : P.parity κ = κ) :
    Defect.Solution ((G.supermatrices q ρ ϖ).matrices (superTypes q ρ) τ)
      ((A.supermatrices q' ρ ϖ).matrices (superTypes q' ρ) τ) hd hc
        (matrices_compatible (superTypes q ρ) τ (super_compatible ϖ hG)) (P.atLoop (κ ^ 2) (P.parity_sq hκ))
          ((g.super ho).ev τ κ hκ) ((δ.super ho).ev τ κ hκ) := by
  refine (singletDefectSolution_iff hd hc (super_compatible ϖ hA) (super_opposite ϖ) (super_opposite ϖ)
    (super_singletType ho hs) (super_singletType ho hs') (super_compatible ϖ hG) (g.super ho) (δ.super ho)).mp
      ⟨?_, ?_⟩ I τ κ hκ hτ
  · rw [singletEta_super ho _ hG hq hs, h1]
    exact Subtype.ext (map_zero _)
  · rw [singletDefectEta_super ho hd hc hA hq hq' hs hs', h2]
    exact Subtype.ext (map_zero _)

end HTProof.Uniform
end
