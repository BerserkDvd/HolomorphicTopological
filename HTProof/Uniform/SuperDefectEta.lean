module

public import HTProof.Uniform.SuperDefect

/-!
# Theories of supermatrices with a defect

Layer D, statement M7 of `SPEC.md`, section 8, with one defect. Let `g` be a uniform coupling of the bulk and `δ` one
on the defect. Let `S(g)` and `S(δ)` be the uniform couplings of the blocks of supermatrices which are written with
supertraces (`Space.super`, `DefectSpace.super`). By `defectEta_super` the vector field on the coupling of the defect
for the theory of the blocks at `(S(g), S(δ))` is `S(η_(Y,∞)(g, δ))`. So if both vector fields are zero at `(g, δ)`, the
values of `S(g)` and `S(δ)` are theories with a defect for all finite sets of indices (`defectSolution_super`). For
`𝔤𝔩(N|M)` these are the theories for all `N` and `M`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Defect Pairing.Defect.Intrinsic

variable {ι κ C B R : Type} [Fintype B] [Ring R] [Algebra ℂ R] {h t r s : ℕ} {q : Types ι C} {q' : Types κ C}
  {ρ : B → C} {ϖ : B → Bool} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}

/-! ## Couplings written with supertraces -/

omit [Fintype B] in
/-- A block of a letter of a bulk field is a letter of a bulk field. -/
theorem defect_isLeft (x : Entry (defectTypes q q' r) ρ) (hx : x.1.1.isLeft = true) :
    ((SuperNames.defect ϖ G A).name x).isLeft = true := by
  obtain ⟨⟨⟨i, b⟩ | i, p, p'⟩, h⟩ := x
  exacts [rfl, hx]

variable (ρ ϖ) in
/-- **The uniform coupling `S(δ)` on the defect** of the theory of the blocks, for a uniform coupling `δ` on the
defect. -/
def DefectSpace.super (δ : DefectSpace q q' G A P) :
    DefectSpace (superTypes q ρ) (superTypes q' ρ) (G.supermatrices q ρ ϖ) (A.supermatrices q' ρ ϖ) P :=
  ⟨superMap R (SuperNames.defect ϖ G A) δ.val, superMap_mem _ defect_isLeft δ.2⟩

variable (ρ ϖ) in
/-- The image under `S` of an interaction on the defect with coefficients in the ideal. -/
def Space.superDefect {d : ℕ} (z : Space (defectTypes q q' r) (theory G.odd A r) P d) :
    Space (defectTypes (superTypes q ρ) (superTypes q' ρ) r)
      (theory (G.supermatrices q ρ ϖ).odd (A.supermatrices q' ρ ϖ) r) P d :=
  ⟨superMap R (SuperNames.defect ϖ G A) z.val, superMap_mem _ (fun _ h => h) z.2⟩

/-! ## The vector field -/

variable (hd : 0 < h+t) (hc : 0 < r+s) (hA : A.fields.Compatible) (hq : Opposite q G) (hq' : Opposite q' A)

variable (ρ ϖ) in
/-- **M7 with a defect: the vector field for couplings written with supertraces.** The vector field on the coupling of
the defect for the theory of the blocks at `(S(g), S(δ))` is `S(η_(Y,∞)(g, δ))`. -/
theorem defectEta_super (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P) :
    defectEta hd hc (super_compatible ϖ hA) (super_opposite ϖ) (super_opposite ϖ) (g.super ρ ϖ) (δ.super ρ ϖ) =
      (defectEta hd hc hA hq hq' g δ).superDefect ρ ϖ := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  obtain ⟨f', hf', hδ⟩ := δ.exists_family
  refine Subtype.ext ?_
  rw [defectEta_eq hd hc _ _ _ _ _ (hf.super (SuperNames.self (r := ρ) ϖ G) fun _ h => h)
    ((f.sum_super _).trans (congrArg _ hg)) (hf'.super (SuperNames.defect ϖ G A) defect_isLeft)
      ((f'.sum_super _).trans (congrArg _ hδ)) (f.vertexBound_super P), TraceFamily.defectEta_super hq hq']
  exact congrArg _ (defectEta_eq hd hc hA hq hq' g δ hf hg hf' hδ le_rfl).symm

variable (hG : G.fields.Compatible)

variable (ρ ϖ) in
/-- **M7: theories of supermatrices with a defect of all sizes.** Let `g` and `δ` be uniform couplings of the bulk and
on the defect at which both vector fields are zero. Then the values of `S(g)` and `S(δ)`, the couplings written with
supertraces, are a theory with a defect for all finite sets of indices, whose types `τ` are even or odd, and for all
even `ħ`. -/
theorem defectSolution_super {g : Space q G P (h+r+(t+s))} {δ : DefectSpace q q' G A P}
    (h1 : eta (Defect.dim_pos hc) hG hq g = 0) (h2 : defectEta hd hc hA hq hq' g δ = 0) {I : Type} [Fintype I]
    (τ : I → B) (ħ : R) (he : P.parity ħ = ħ) :
    Defect.Solution ((G.supermatrices q ρ ϖ).matrices (superTypes q ρ) τ)
      ((A.supermatrices q' ρ ϖ).matrices (superTypes q' ρ) τ) hd hc
        (matrices_compatible (superTypes q ρ) τ (super_compatible ϖ hG)) (P.atLoop ħ he) ((g.super ρ ϖ).ev τ ħ he)
          ((δ.super ρ ϖ).ev τ ħ he) := by
  refine (defectSolution_iff hd hc (super_compatible ϖ hA) (super_opposite ϖ) (super_opposite ϖ)
    (super_compatible ϖ hG) (g.super ρ ϖ) (δ.super ρ ϖ)).mp ⟨?_, ?_⟩ I τ ħ he
  · rw [eta_super ρ ϖ _ hG hq, h1, Space.super_zero]
  · rw [defectEta_super ρ ϖ hd hc hA hq hq', h2]
    exact Subtype.ext (map_zero _)

end HTProof.Uniform
end
