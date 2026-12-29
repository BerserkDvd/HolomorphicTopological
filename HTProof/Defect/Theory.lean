module

public import HTProof.Bulk.Heat
public import HTProof.Fields.FiniteCouplingExistence
public import HTProof.Fields.FiniteCouplingOrdered

/-!
# A bulk theory with one defect: the main theorems

Layer D, for statements D8 and D12 of `SPEC.md`, section 7, that is, for statements D1 to D4 for a
theory with a defect. The sums over graphs have the signs of Wick's theorem. The bulk is
`X = ℂ^(h+r) × ℝ^(t+s)` and the defect is `Y = ℂ^h × ℝ^t`, with `h+t > 0` and `r+s > 0`. For a
point, `h = t = 0`, see `Defect/Point.lean`.

* `G` is the free theory in the bulk. Its fields are defined on all of `X`. `A` is the free theory
  on the defect. Its index type is empty if the defect has no fields of its own.
* The coupling `g` is an interaction in the bulk, with coefficients in the ideal of the parameters.
  The coupling `δ` (`FiniteCoupling`) is an interaction on the defect: a polynomial in the fields of
  `A` and in the restrictions of the bulk fields, with all their holomorphic derivatives, also those
  normal to the defect, modulo total derivatives along the defect and constants. The coefficients of
  the terms with a field of `A` are in the ideal. The coefficients of the other terms are arbitrary,
  for example complex numbers.

**The theorems.**

* `offShell`: for all couplings the regulated sums have a limit at every scale `L > 0`, without
  counterterms: the effective action. The left side of the master equation, the anomaly, is the
  derivative of the effective action along the vector field `(η(g), η_Y(g, δ))`, which squares to
  zero.
* `solve`, `Solution.theory`, `Solution.master`: if `η(g) = 0` and `η_Y(g, δ) = 0`, the couplings
  define a theory, and the master equation holds at every scale.
* `solution_iff`, `solution_iff_theory`: conversely, the master equation at one scale implies both
  equations.
* `Solution.bulkSolution`: the bulk of a theory with a defect is a theory in the sense of
  `HTProof.Bulk`. The defect adds one equation and does not change the one of the bulk.

In Lean `η(g)` is `G.eta` at the loop parameter `Bulk.signed`, as for bulk theories, and `η_Y(g, δ)`
is `defectEta`, which contains the signs. `defectEta_eq` is the formula of `SPEC.md` as a sum over
the tight graphs. The regulated sums are sums of Feynman integrals with the propagators `P_ε^L`
(`Finite.regulated_sum` and `Finite.anomaly_sum` in `Fields/DefectFeynmanSums.lean`). The anomaly is
defined as a sum over graphs. That it is `QW + ħΔW + ½{W,W}` for the effective action `W` is not
proved. Constants are dropped in the couplings and in the vector field. So for `(h,t) = (0,1)` a
BRST charge on the line whose square is a nonzero constant is accepted.

**Sources.** The couplings of a theory with a defect and the vector field `(η, η_Y)` are due to
Gaiotto–Kulp–Wu (arXiv:2403.13049, sections "Further Structures and Defect Brackets" and "Defect
Integrals"). For topological theories sums over graphs with vertices in the bulk and on a boundary
line, a knot or a submanifold, and their convergence, are older: Kontsevich (q-alg/9709040, section
6) and, after a paper of Bott and Taubes, Altschuler–Freidel (q-alg/9603010), D. Thurston
(math/9901110) and Cattaneo–Rossi (math-ph/0210037). For Chern–Simons theory with fermions on a line
see Costello–Francis–Gwilliam (arXiv:2602.12412). More is in the section "Sources" of the README.
-/

@[expose] public section
noncomputable section
namespace HTProof.Defect

open HTProof.Pairing Operator Filter Topology OddExtension
open HTProof.Pairing.Defect (dim_pos Presentation)
open HTProof.Pairing.Defect.Intrinsic
open scoped TensorProduct Classical

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ}
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (hd : 0 < h+t) (hc : 0 < r+s)
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (P : Parameters R)
  (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P)

/-- **The free theory on the defect with all fields which occur in the interactions there**: the
fields of `A` with their pairing, and the restrictions of the fields of the bulk and of their normal
holomorphic derivatives, which are not paired. -/
abbrev defectTheory : PairingData (Label ι κ r) h t := theory G.odd A r

/-- **The vector field on the coupling of the defect**, `η_Y(g, δ)`. It is an interaction on the
defect with coefficients in the ideal of the parameters. -/
abbrev defectEta : (defectTheory G A).SpaceAt P (h+t+1) := FiniteCoupling.eta hd hc g δ

include hG hA in
/-- **The formula of `SPEC.md`, section 7, for the vector field**, for any words which present the
couplings and every sufficiently large bound `N` for the numbers of vertices: eta of the theory on
the defect at `δ`, plus `(-1)^(h+t)` times the sum over the tight graphs with vertices in the bulk
and on the defect (`Finite.orderedEta`). -/
theorem defectEta_eq (B : Presentation G P (h+r+(t+s)) g) {y : Family (Label ι κ r) h R}
    (hy : Presents G A P y δ.val) {N : ℕ} (hN : Finite.vertexBound P (.ofPresentation B) ≤ N) :
    (defectEta G A hd hc P g δ).val =
      (defectTheory G A).finiteEta hd (PairingData.loopSign (h+t) • P.hbar) y.word y.parity y.coeff
        N + (-1 : ℂ)^(h+t) • Finite.orderedEta G A P.hbar (.ofPresentation B) y N :=
  FiniteCoupling.eta_eq_ordered hG hA hd hc B hy hN

/-- **The master equation at the scale `L`**: the anomaly of the effective action is zero on all
test fields `φ` in the bulk and `ψ` on the defect. -/
def Master (L : ℝ) : Prop :=
  ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd (h+r) (t+s) σ J)
    (ψ : TestField A.odd h t σ J), FiniteCoupling.anomaly φ ψ g δ L = 0

/-- Statements D1 to D3 for a theory with a defect, before imposing any equation. -/
structure OffShell : Prop where
  /-- D1, the component in the bulk. -/
  square : G.variation (dim_pos hc) hG (Bulk.signed (h+r) (t+s) P) g
    (G.eta (dim_pos hc) hG (Bulk.signed (h+r) (t+s) P) g) = 0
  /-- D1, the component on the defect. The coefficient of a new odd parameter `θ` in the vector
  field at the couplings shifted by `θ` times the vector field is zero. -/
  defectSquare : (coeff P.parity).lTensor _ (FiniteCoupling.eta (P := P.extend) hd hc
    (G.shiftCoupling P g (bulkEta hG (dim_pos hc) g)) (δ.shift (defectEta G A hd hc P g δ))).val = 0
  /-- D2. For `L → 0` the effective action tends to the integral of `g` over the bulk plus the
  integral of `δ` over the defect. -/
  smallScale : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) {M : Type}
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul ℂ M] (p : Response σ R →ₗ[ℂ] M),
    Tendsto (fun L => p (FiniteCoupling.action φ ψ g δ L)) (𝓝[>] 0)
      (𝓝 (p ((G.integratedClass φ).rTensor R g.val + (integral G.odd A φ ψ).rTensor R δ.val)))
  /-- D2 and D3. For any words which present the couplings the regulated sums over the connected
  graphs with fewer than `N` vertices, and their anomalies, converge for `ε → 0`, if `N` is large
  enough. -/
  limits : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) {M : Type}
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul ℂ M] (p : Response σ R →ₗ[ℂ] M) (B : Presentation G P (h+r+(t+s)) g)
    (y : Family (Label ι κ r) h R), Presents G A P y δ.val →
    ∀ N ≥ Finite.vertexBound P (.ofPresentation B), ∀ L : ℝ, 0 < L →
    Tendsto (fun ε => p (Finite.regulated φ ψ P.hbar (.ofPresentation B) y N ε L)) (𝓝[>] 0)
      (𝓝 (p (FiniteCoupling.action φ ψ g δ L))) ∧
    Tendsto (fun ε => p (Finite.regulatedAnomaly φ ψ P.hbar (.ofPresentation B) y N ε L)) (𝓝[>] 0)
      (𝓝 (p (FiniteCoupling.anomaly φ ψ g δ L)))
  /-- D3. The anomaly is minus the coefficient of `θ` on the right in the action at the couplings
  shifted by `θ` times the vector field. -/
  ward : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) (L : ℝ), 0 < L →
    FiniteCoupling.anomaly φ ψ g δ L = -(coeff P.parity).lTensor _
      (FiniteCoupling.action (P := P.extend) φ ψ (G.shiftCoupling P g (bulkEta hG (dim_pos hc) g))
        (δ.shift (defectEta G A hd hc P g δ)) L)

include hA in
/-- D1 to D3 hold for all couplings, with no equation on `g` or `δ`. -/
theorem offShell : OffShell G A hd hc hG P g δ where
  square := G.eta_square (dim_pos hc) hG (Bulk.signed (h+r) (t+s) P) g
  defectSquare := FiniteCoupling.square_zero hG hA hd hc g δ
  smallScale φ ψ _ _ _ _ _ _ p := FiniteCoupling.action_small hd hc φ ψ g δ p
  limits φ ψ _ _ _ _ _ _ p B y hy N hN L hL := by
    rw [FiniteCoupling.action_eq hG hA hd hc φ ψ B hy hN hL,
      FiniteCoupling.anomaly_eq hG hA hd hc φ ψ B hy hN hL]
    exact ⟨Finite.tendsto_regulated φ ψ P.hbar _ y p N hd hc hL,
      Finite.tendsto_regulatedAnomaly φ ψ P.hbar _ y p N hd hc hL⟩
  ward φ ψ L hL := by
    obtain ⟨B⟩ := Pairing.Defect.presentation_exists G P _ g
    obtain ⟨y, hy⟩ := δ.prop
    rw [FiniteCoupling.anomaly_eq hG hA hd hc φ ψ B hy le_rfl hL,
      FiniteCoupling.anomaly_variation hG hA hd hc φ ψ B hy le_rfl hL]

/-- **A theory with a defect needs two equations.** The first one is that of the bulk alone. All
analytic and algebraic consequences below are derived from them. -/
structure Solution : Prop where
  /-- The coupling of the bulk is a zero of eta. -/
  bulk : G.eta (dim_pos hc) hG (Bulk.signed (h+r) (t+s) P) g = 0
  /-- The vector field on the coupling of the defect is zero. -/
  defect : defectEta G A hd hc P g δ = 0

/-- A pair of couplings which satisfies both equations is a solution. -/
theorem solve (h₁ : G.eta (dim_pos hc) hG (Bulk.signed (h+r) (t+s) P) g = 0)
    (h₂ : defectEta G A hd hc P g δ = 0) : Solution G A hd hc hG P g δ := ⟨h₁, h₂⟩

include hA

/-- D4. The master equation on all test fields at a *single* scale is equivalent to the two
equations. -/
theorem solution_iff (L : ℝ) (hL : 0 < L) :
    Solution G A hd hc hG P g δ ↔ Master G A P g δ L := by
  obtain ⟨B⟩ := Pairing.Defect.presentation_exists G P _ g
  obtain ⟨y, hy⟩ := δ.prop
  refine Iff.trans ⟨fun s => ⟨s.bulk, s.defect⟩, fun s => ⟨s.1, s.2⟩⟩
    ((FiniteCoupling.consistency hG hA hd hc B hy le_rfl hL).symm.trans ?_)
  constructor
  · intro H σ J _ _ _ φ ψ
    rw [FiniteCoupling.anomaly_eq hG hA hd hc φ ψ B hy le_rfl hL]
    exact H φ ψ
  · intro H σ J _ _ _ φ ψ
    rw [← FiniteCoupling.anomaly_eq hG hA hd hc φ ψ B hy le_rfl hL]
    exact H φ ψ

/-- **The existence theorem.** The couplings define a perturbative theory
(`FiniteCoupling.IsTheory`) if and only if they solve the two equations: on all test fields there is
an effective action at every scale, the limit of the regulated sums without counterterms, which
tends to the integral of the couplings at small scales, and the left side of the regulated master
equation tends to zero. -/
theorem solution_iff_theory :
    Solution G A hd hc hG P g δ ↔ FiniteCoupling.IsTheory g δ :=
  Iff.trans ⟨fun s => ⟨s.bulk, s.defect⟩, fun s => ⟨s.1, s.2⟩⟩
    (FiniteCoupling.isTheory_iff hG hA hd hc).symm

namespace Solution

variable {G A hd hc hG P g δ} (S : Solution G A hd hc hG P g δ)

include S

/-- The couplings define a perturbative theory. -/
theorem theory : FiniteCoupling.IsTheory g δ := (solution_iff_theory G A hd hc hG hA P g δ).mp S

/-- The master equation holds at every scale. -/
theorem master (L : ℝ) (hL : 0 < L) : Master G A P g δ L :=
  (solution_iff G A hd hc hG hA P g δ L hL).mp S

omit hA in
/-- **The bulk of a theory with a defect is a theory**: the coupling `g` alone solves the equation
of `HTProof.Bulk`. -/
theorem bulkSolution : Bulk.Solution G (dim_pos hc) hG P g := ⟨S.bulk⟩

end Solution

omit hA in
/-- **The trivial defect.** Every bulk theory has the solution `δ = 0` on every defect. -/
theorem trivial (hA : A.fields.Compatible) (S : Bulk.Solution G (dim_pos hc) hG P g) :
    Solution G A hd hc hG P g (.ofSmall 0) :=
  ⟨S.zero, (FiniteCoupling.eta_ofSmall hA hd hc g 0).trans (defectEta_zero hA hd hc g)⟩

end HTProof.Defect
end
