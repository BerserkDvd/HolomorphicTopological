module

public import HTProof.Bulk.Heat
public import HTProof.Fields.OrientedWeightOrdered
public import HTProof.Fields.OrientedWickExistence
public import HTProof.Fields.OrientedWickSquare

/-!
# Interactions at a point, and defects without fields of their own: the main theorems

Layer D, for statement D8 of `SPEC.md`, section 7, that is, for statements D1 to D4 for a defect
`ℂ^h × ℝ^t` in `ℂ^(h+r) × ℝ^(t+s)`, `r+s > 0`, without fields of its own. Here the defect can be a
point, `h = t = 0`. The coupling `δ` on the defect is a polynomial in the restrictions of the bulk
fields, with all their holomorphic derivatives, modulo total derivatives along the defect and
constants. At a point there are no total derivatives, so `δ` is a local operator up to a constant.
Its coefficients are in the ideal of the parameters. For `h+t > 0` the coefficients can be
arbitrary, see `Defect/Theory.lean` with an empty set of fields on the defect.

* `solution_iff`, `solution_iff_theory`: the couplings define a theory if and only if `η(g) = 0` and
  `η_Y(g, δ) = 0`, and this is equivalent to the master equation at one scale.
* `offShell`: limits without counterterms and the Ward identity, for all couplings.

The equation on the defect is one for the interactions, so a constant is dropped, and an anomaly
which is a constant is not seen. The part of `η_Y(g, δ)` which is linear in `δ` is the BRST
transformation of the local operator `δ` up to a sign and up to its constant term.

A point with fields of its own, for example a finite-dimensional space of states at the point, is
not covered.

For the sources see `Defect/Theory.lean` and `Examples/LocalOperator.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Defect.Point

open HTProof.Pairing Operator Filter Topology OddExtension
open HTProof.Pairing.Defect (dim_pos Presentation labels interaction combined presentation_exists)
open HTProof.Pairing.Defect.Intrinsic (bulkEta)
open scoped TensorProduct Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ}
  (G : PairingData ι (h+r) (t+s)) (hc : 0 < r+s) (hG : G.fields.Compatible) (P : Parameters R)
  (g : G.SpaceAt P (h+r+(t+s))) (δ : Pairing.Defect.Coupling G.odd P h t r)

/-- **The vector field on the coupling of the defect**, `η_Y(g, δ)`. -/
abbrev pointEta : (labels G.odd h t r).SpaceAt P (h+t+1) := Pairing.Defect.Oriented.defectEta hc g δ

include hG in
/-- **The formula of `SPEC.md`, section 7**: `(-1)^(h+t)` times the sum over the tight graphs with a
vertex on the defect, for any words which present the couplings. -/
theorem pointEta_eq (B : Presentation G P (h+r+(t+s)) g)
    (Y : Presentation (labels G.odd h t r) P (h+t) δ) : (pointEta G hc P g δ).val =
      (-1 : ℂ) ^ (h+t) • Pairing.Defect.Oriented.orderedEta B Y :=
  Pairing.Defect.Oriented.defectEta_eq_ordered B Y hG hc

/-- **The master equation at the scale `L`**: the anomaly of the effective action, computed from any
words which present the couplings, is zero on all test fields. -/
def Master (L : ℝ) : Prop :=
  ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd (h+r) (t+s) σ J)
    (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (labels G.odd h t r) P (h+t) δ),
    Pairing.Defect.Oriented.wickAnomaly φ B Y hG hc L = 0

/-- Statements D1 to D3 before imposing any equation. -/
structure OffShell : Prop where
  /-- D1, the component in the bulk. -/
  square : G.variation (dim_pos hc) hG (Bulk.signed (h+r) (t+s) P) g
    (G.eta (dim_pos hc) hG (Bulk.signed (h+r) (t+s) P) g) = 0
  /-- D1, the component on the defect. The coefficient of a new odd parameter `θ` in the vector
  field at the couplings shifted by `θ` times the vector field is zero. -/
  defectSquare : (coeff P.parity).lTensor _ (Pairing.Defect.Oriented.defectEta (P := P.extend) hc
    (G.shiftCoupling P g (bulkEta hG (dim_pos hc) g))
    ((labels G.odd h t r).shiftCoupling P δ (pointEta G hc P g δ))).val = 0
  /-- D2 and D3. For any words which present the couplings the regulated sums and their anomalies
  converge for `ε → 0`, and for `L → 0` the effective action tends to the integral of `g` over the
  bulk plus the integral of `δ` over the defect, or its value at the point. -/
  limits : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+r) (t+s) σ J) {M : Type} [AddCommGroup M] [Module ℂ M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℂ M]
    (p : Response σ R →ₗ[ℂ] M) (B : Presentation G P (h+r+(t+s)) g)
    (Y : Presentation (labels G.odd h t r) P (h+t) δ),
    Tendsto (fun L => p (Pairing.Defect.Oriented.wickAction φ B Y hG hc L)) (𝓝[>] 0)
      (𝓝 (p (combined G P g δ φ))) ∧
    ∀ b : ℕ, P.ideal ^ b = ⊥ → ∀ L : ℝ, 0 < L →
    Tendsto (fun ε => p (Pairing.Defect.Oriented.wickRegulated φ B Y b ε L)) (𝓝[>] 0)
      (𝓝 (p (Pairing.Defect.Oriented.wickAction φ B Y hG hc L))) ∧
    Tendsto (fun ε => p (Pairing.Defect.Oriented.wickRegulatedAnomaly φ B Y b ε L)) (𝓝[>] 0)
      (𝓝 (p (Pairing.Defect.Oriented.wickAnomaly φ B Y hG hc L)))
  /-- D3. The anomaly is minus the coefficient of `θ` on the right in the action at the couplings
  shifted by `θ` times the vector field. -/
  ward : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+r) (t+s) σ J) (B : Presentation G P (h+r+(t+s)) g)
    (Y : Presentation (labels G.odd h t r) P (h+t) δ) (L : ℝ), 0 < L →
    Pairing.Defect.Oriented.wickAnomaly φ B Y hG hc L = -(coeff P.parity).lTensor _
      (Pairing.Defect.Oriented.coupledAction (P := P.extend) hG hc φ
        (G.shiftCoupling P g (bulkEta hG (dim_pos hc) g))
        ((labels G.odd h t r).shiftCoupling P δ (pointEta G hc P g δ)) L)

/-- D1 to D3 hold for all couplings. -/
theorem offShell : OffShell G hc hG P g δ where
  square := G.eta_square (dim_pos hc) hG (Bulk.signed (h+r) (t+s) P) g
  defectSquare := Pairing.Defect.Oriented.square_zero hG hc g δ
  limits φ _ _ _ _ _ _ p B Y := ⟨Pairing.Defect.Oriented.wickAction_small φ B Y hG hc p,
    fun _ hb _ hL => ⟨Pairing.Defect.Oriented.tendsto_wickAction φ B Y hG hc p hb hL,
      Pairing.Defect.Oriented.tendsto_wickAnomaly φ B Y hG hc p hb hL⟩⟩
  ward φ B Y _ hL := Pairing.Defect.Oriented.wickAnomaly_variation hG hc φ B Y hL

/-- **The two equations** for a theory with an interaction at a point, or on a defect without fields
of its own. -/
structure Solution : Prop where
  /-- The coupling of the bulk is a zero of eta. -/
  bulk : G.eta (dim_pos hc) hG (Bulk.signed (h+r) (t+s) P) g = 0
  /-- The vector field on the coupling of the defect is zero. -/
  defect : pointEta G hc P g δ = 0

/-- A pair of couplings which satisfies both equations is a solution. -/
theorem solve (h₁ : G.eta (dim_pos hc) hG (Bulk.signed (h+r) (t+s) P) g = 0)
    (h₂ : pointEta G hc P g δ = 0) : Solution G hc hG P g δ := ⟨h₁, h₂⟩

/-- D4. The master equation on all test fields at a *single* scale is equivalent to the two
equations. -/
theorem solution_iff (L : ℝ) (hL : 0 < L) : Solution G hc hG P g δ ↔ Master G hc hG P g δ L := by
  constructor
  · intro S σ J _ _ _ φ B Y
    exact (Pairing.Defect.Oriented.wick_consistency hG hc B Y hL).mpr ⟨S.bulk, S.defect⟩ φ
  · intro H
    obtain ⟨B⟩ := presentation_exists G P _ g
    obtain ⟨Y⟩ := presentation_exists (labels G.odd h t r) P _ δ
    have h1 := (Pairing.Defect.Oriented.wick_consistency hG hc B Y hL).mp fun φ => H φ B Y
    exact ⟨h1.1, h1.2⟩

/-- **The existence theorem.** The couplings define a perturbative theory
(`Pairing.Defect.Oriented.IsTheory`) if and only if they solve the two equations. -/
theorem solution_iff_theory :
    Solution G hc hG P g δ ↔ Pairing.Defect.Oriented.IsTheory (P := P) g δ :=
  Iff.trans ⟨fun s => ⟨s.bulk, s.defect⟩, fun s => ⟨s.1, s.2⟩⟩
    (Pairing.Defect.Oriented.isTheory_iff hG hc).symm

namespace Solution

variable {G hc hG P g δ} (S : Solution G hc hG P g δ)

include S

/-- The couplings define a perturbative theory. -/
theorem theory : Pairing.Defect.Oriented.IsTheory (P := P) g δ :=
  (solution_iff_theory G hc hG P g δ).mp S

/-- The master equation holds at every scale. -/
theorem master (L : ℝ) (hL : 0 < L) : Master G hc hG P g δ L :=
  (solution_iff G hc hG P g δ L hL).mp S

/-- The bulk of a theory with a defect is a theory in the sense of `HTProof.Bulk`. -/
theorem bulkSolution : Bulk.Solution G (dim_pos hc) hG P g := ⟨S.bulk⟩

end Solution

end HTProof.Defect.Point
end
