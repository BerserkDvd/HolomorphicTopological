module

public import HTProof.Uniform.DefectMaster
public import HTProof.Uniform.SuperAction
public import HTProof.Uniform.SuperDefectEta
public import HTProof.Uniform.SuperDefectExpansion

/-!
# The effective action for supermatrices with a defect

Layer D, statement M7 of `SPEC.md`, section 8, with one defect. Let `S(g)` and `S(δ)` be the uniform couplings of the
blocks of supermatrices which are written with supertraces, for a uniform coupling `g` of the bulk and `δ` on the
defect. Let `φ` and `ψ` be test fields of the bulk and of the defect with values in supermatrices. The part of the
effective action of `(S(g), S(δ))` of the genus `k` with `b` traces at the parameters `λ_β` is the sum over the graphs
with supertraces, at the sums of the `(-1)^(ϖ β) λ_β` with `ρ β = a` in the place of `ν_a` (`defectActionAt_super`). So
it depends on the `λ_β` only through these sums (`defectActionAt_super_congr`). The same holds for the left side of the
master equation.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Defect Pairing.Defect.Intrinsic
open scoped Classical

variable {ι κ C B I σ J R : Type} [Fintype B] [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t r s : ℕ} {q : Types ι C} {q' : Types κ C} {ρ : B → C} {ϖ : B → Bool} {τ : I → B} [Fintype I]
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}

/-! ## Families of words -/

section Family

variable (f : TraceFamily q (h+r) (Coeff C R)) (f' : TraceFamily (defectTypes q q' r) h (Coeff C R)) (N : ℕ)
  (φ : TestField ((G.supermatrices q ρ ϖ).matrices (superTypes q ρ) τ).odd (h+r) (t+s) σ J)
  (ψ : TestField ((A.supermatrices q' ρ ϖ).matrices (superTypes q' ρ) τ).odd h t σ J) (L : ℝ)

/-- **The sum over the graphs with supertraces** for the effective action of a theory with a defect, by the number of
the supertraces. -/
def TraceFamily.superDefectAction : ℕ →₀ Response σ (Coeff C R) :=
  f.superDefectSum f' (wickOrientation h t r s) N φ ψ (TestIntegral.effective L)
    (fun d => Graph.Defect.value d.density L) wickOrder

/-- The sum over the graphs with supertraces for the left side of the master equation. -/
def TraceFamily.superDefectAnomaly : ℕ →₀ Response σ (Coeff C R) :=
  f.superDefectSum f' (masterOrientation h t r s) N φ ψ (TestIntegral.insertion L) (fun d => d.anomaly L) masterOrder

end Family

/-! ## The effective action -/

variable (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hq : Opposite q G)
  (hq' : Opposite q' A) (g : Space q G P (h+r+(t+s))) (δ : DefectSpace q q' G A P)
  (φ : TestField ((G.supermatrices q ρ ϖ).matrices (superTypes q ρ) τ).odd (h+r) (t+s) σ J)
  (ψ : TestField ((A.supermatrices q' ρ ϖ).matrices (superTypes q' ρ) τ).odd h t σ J) {L : ℝ} (hL : 0 < L)
  (l : B → {x : R // P.parity x = x}) (k b : ℕ)
include hd hc hG hA hq hq' hL

section Presentation

variable {f : TraceFamily q (h+r) (Coeff C R)} (hf : f.Good G.odd P (fun _ => False) (h+r+(t+s)))
  (hg : f.sum G.odd = g.val) {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}
  (hf' : f'.Good (theory G.odd A r).odd P (fun l => l.isLeft = true) (h+t))
  (hδ : f'.sum (theory G.odd A r).odd = δ.val) {N : ℕ} (hN : f.vertexBound P ≤ N)
include hf hg hf' hδ hN

/-- **M7 with a defect: the effective action for couplings written with supertraces.** For every presentation of `g` and
`δ` by words the effective action of `(S(g), S(δ))` is the image under `S` of the sum over the graphs with
supertraces. -/
theorem defectAction_super : defectAction (g.super ρ ϖ) (δ.super ρ ϖ) φ ψ L =
    superWords R ρ ϖ (Grassmann σ) (f.superDefectAction f' N φ ψ L) := by
  rw [defectAction_eq (g.super ρ ϖ) (δ.super ρ ϖ) φ ψ hd hc (super_compatible ϖ hG) (super_compatible ϖ hA)
    (super_opposite ϖ) (super_opposite ϖ) hL (hf.super (SuperNames.self (r := ρ) ϖ G) fun _ h => h)
      ((f.sum_super _).trans (congrArg _ hg)) (hf'.super (SuperNames.defect ϖ G A) defect_isLeft)
        ((f'.sum_super _).trans (congrArg _ hδ)) ((f.vertexBound_super P).trans hN)]
  exact TraceFamily.defectSum_super f f' _ N φ ψ _ _ _ hq hq'

/-- The left side of the master equation for couplings written with supertraces. -/
theorem defectAnomaly_super : defectAnomaly (g.super ρ ϖ) (δ.super ρ ϖ) φ ψ L =
    superWords R ρ ϖ (Grassmann σ) (f.superDefectAnomaly f' N φ ψ L) := by
  rw [defectAnomaly_eq (g.super ρ ϖ) (δ.super ρ ϖ) φ ψ hd hc (super_compatible ϖ hG) (super_compatible ϖ hA)
    (super_opposite ϖ) (super_opposite ϖ) hL (hf.super (SuperNames.self (r := ρ) ϖ G) fun _ h => h)
      ((f.sum_super _).trans (congrArg _ hg)) (hf'.super (SuperNames.defect ϖ G A) defect_isLeft)
        ((f'.sum_super _).trans (congrArg _ hδ)) ((f.vertexBound_super P).trans hN)]
  exact TraceFamily.defectSum_super f f' _ N φ ψ _ _ _ hq hq'

/-- **M7 with a defect: the parts of the effective action** of the genus `k` with `b` traces. The parameters `λ_β` enter
only through the sums of the `(-1)^(ϖ β) λ_β` with `ρ β = a`, which are in the place of `ν_a`. -/
theorem defectActionAt_super : defectActionAt (g.super ρ ϖ) (δ.super ρ ϖ) φ ψ L l k b =
    partAt P (superParameter ρ ϖ P l) k b (f.superDefectAction f' N φ ψ L) := by
  rw [defectActionAt, defectAction_super hd hc hG hA hq hq' g δ φ ψ hL hf hg hf' hδ hN, partAt_super]

/-- The parts of the left side of the master equation. -/
theorem defectAnomalyAt_super : defectAnomalyAt (g.super ρ ϖ) (δ.super ρ ϖ) φ ψ L l k b =
    partAt P (superParameter ρ ϖ P l) k b (f.superDefectAnomaly f' N φ ψ L) := by
  rw [defectAnomalyAt, defectAnomaly_super hd hc hG hA hq hq' g δ φ ψ hL hf hg hf' hδ hN, partAt_super]

end Presentation

variable {l} {l' : B → {x : R // P.parity x = x}} (hl : superParameter ρ ϖ P l = superParameter ρ ϖ P l')
include hl

/-- **M7 with a defect: only the differences of the numbers of even and odd indices enter.** The parts of the effective
action of `(S(g), S(δ))` at `λ` and at `λ'` are equal if for every `a` the sums of the `(-1)^(ϖ β) λ_β` and of the
`(-1)^(ϖ β) λ'_β` over the `β` with `ρ β = a` are equal. -/
theorem defectActionAt_super_congr : defectActionAt (g.super ρ ϖ) (δ.super ρ ϖ) φ ψ L l k b =
    defectActionAt (g.super ρ ϖ) (δ.super ρ ϖ) φ ψ L l' k b := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  obtain ⟨f', hf', hδ⟩ := δ.exists_family
  rw [defectActionAt_super hd hc hG hA hq hq' g δ φ ψ hL l k b hf hg hf' hδ le_rfl,
    defectActionAt_super hd hc hG hA hq hq' g δ φ ψ hL l' k b hf hg hf' hδ le_rfl, hl]

/-- The same for the parts of the left side of the master equation. -/
theorem defectAnomalyAt_super_congr : defectAnomalyAt (g.super ρ ϖ) (δ.super ρ ϖ) φ ψ L l k b =
    defectAnomalyAt (g.super ρ ϖ) (δ.super ρ ϖ) φ ψ L l' k b := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  obtain ⟨f', hf', hδ⟩ := δ.exists_family
  rw [defectAnomalyAt_super hd hc hG hA hq hq' g δ φ ψ hL l k b hf hg hf' hδ le_rfl,
    defectAnomalyAt_super hd hc hG hA hq hq' g δ φ ψ hL l' k b hf hg hf' hδ le_rfl, hl]

end HTProof.Uniform
end
