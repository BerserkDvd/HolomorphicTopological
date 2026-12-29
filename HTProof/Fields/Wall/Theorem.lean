module

public import HTProof.Fields.DeformationFlow
public import HTProof.Fields.FiniteCouplingExistence
public import HTProof.Fields.Wall.Natural

/-!
# The existence theorem for a wall between two bulk couplings

Layer D, statement D13 of `SPEC.md`. The bulk is `X = ℂ^h × ℝ^(t+1)` with a free HT theory. The wall
`Y = ℂ^h × ℝ^t` is where the last real coordinate `u`, the height, is zero, with `h+t > 0`. There
can be further fields on the wall, with their own free HT theory. The interaction is given by

* a coupling `g₀` of the bulk, for `u < 0`, below the wall,
* a coupling `g₁` of the bulk, for `u > 0`, above the wall,
* a coupling `δ` on the wall, in the fields of the wall and in the restrictions of the bulk fields.

In `SPEC.md` the bulk couplings are called `g₋` and `g₊`. The three couplings are interactions with
coefficients in the parameters: polynomials in the fields and their holomorphic derivatives, modulo
total derivatives and constants. All these derivatives are along the wall. The coefficients of `g₀`
and `g₁` are in the nilpotent ideal of the parameters. In `δ` this is required only for the terms
with a letter of the fields on the wall. The other coefficients are arbitrary, for example complex
numbers, as in statement D12.

**The sums over graphs.** They are the ones of statements D8 and D12, with one change: the position
of a bulk vertex with a word of `g₀` is integrated only over `u < 0`, and that of a vertex with a
word of `g₁` only over `u > 0` (`regulated`, `action`). The propagators are the ones of the
free theory on `X`, and they join vertices on both sides of the wall. The anomaly, the left side of
the master equation, has two kinds of terms (`regulatedAnomaly`, `anomaly`): in one of them an edge
of the graph has the heat kernel at the scale `L` in place of its propagator, and in the other one
the differential acts on the test fields. The step functions are not differentiated. So by Stokes'
theorem a bulk vertex without edges gives the integral of its density over the wall, with the sign
`+` for `g₁` and `-` for `g₀`.

**The theorem** (`isTheory_iff`). The three couplings define a perturbative theory (`IsTheory`) if
and only if

  `η(g₀) = 0`, `η(g₁) = 0` and `η_Y(g₀, g₁, δ) = 0`.

So each of the two bulk couplings has to satisfy the Maurer–Cartan equation of the bulk, and there
is one more equation, for an interaction on the wall, that is, modulo total derivatives and
constants. Every solution gives an effective action at each scale `L > 0`, which is the limit of the
regulated sums, without counterterms (`tendsto_regulated`), and which solves the master equation. As
`L → 0` it tends to the integral of `g₀` over `u < 0`, plus the integral of `g₁` over `u > 0`, plus
the integral of `δ` over the wall (`effectiveAction_small`).
As in statement D8 the master equation is meant as a statement about sums over graphs
(`IntrinsicWickExistence.lean`).

In `consistency` the anomaly has to vanish on all test fields and at all scales `L > 0`. As in
statement D12 it is enough that it vanishes at one scale (`consistency_one_scale` in
`OneScale.lean`).

For all couplings, without any equation, the following is proved.

* `anomaly_variation` (D3): the anomaly is minus the coefficient of a new odd parameter `θ` in the
  action for `g₀ + θ η(g₀)`, `g₁ + θ η(g₁)` and `δ + θ η_Y(g₀, g₁, δ)`, where `θ` is written on the
  right of its coefficient. This is the coefficient for `θ` on the left because the action is even,
  which is not a theorem here.
* `eta_unique`: the vector field is determined by this, for all test fields and all scales.
* `effectiveAnomaly_small`: the anomaly tends for `L → 0` to the integral of `η(g₀)` over `u < 0`
  plus the integral of `η(g₁)` over `u > 0`, with the sign `(-1)^(h+t+1)`, plus the integral of
  `η_Y(g₀, g₁, δ)` over the wall, with the sign `(-1)^(h+t)`.
* `square_zero` (D1): the vector field squares to zero. This is the component on the wall, and the
  components in the bulk are in `Intrinsic.square_zero`.
* `eta_same`: for `g₀ = g₁ = g` it is the vector field of statement D12, and `action_same`: so are
  the actions. So D13 contains D12 for a wall (`isTheory_same`).
* `action_eq`, `anomaly_eq`, `eta_eq`: the sums over graphs depend only on the three couplings, not
  on the words which present them.
* If no two fields in `g₀`, `g₁` and the bulk fields in `δ` are paired, then `η_Y(g₀, g₁, δ)` is
  `(-1)^(h+t) (g₁ - g₀)|_Y + η_Y(0, δ)` (`eta_unpaired` in `Difference.lean`). The first term comes
  from the bulk vertices without edges.

**Boundary conditions** are not treated here. For `g₀ = 0` there is no
vertex below the wall, and two equations are left (`isTheory_above`). The fields are still defined
on both sides, and the propagators are those of the free theory on `X`. So this is an interface with
a free theory, not a theory on a half space. A boundary condition needs in addition terms of `δ`
which are quadratic in the restrictions of the bulk fields, with complex coefficients, at which the
fields jump. Such terms are allowed in the theorem, but their effect is not described here.

**The proof** reduces the theorem to statement D12. Add to the bulk theory an even field `e` and its
conjugate `f`, which occur in no other pairing. Let `f` have the source `(-1)^(h+t) f` on the wall.
In a graph a source is a leaf, which is joined to a letter `e` of another vertex. Let `u` be the
height of this vertex. The propagator of the leaf, integrated over the wall and over the scales up
to `L`, is `½ sign u - ½ erf (u/√L)`. A letter `e` can also be free, and then it gives its test
function. For the test function `½ + ½ erf (u/√L)` the two contributions add up to the step function
which is `0` for `u < 0` and `1` for `u > 0`. So the sums for the wall are limits of the sums of
statement D12 for the bulk coupling `g₀ + e (g₁ - g₀)` and the coupling `δ` together with the
source. The test functions of `e` have compact support and approach the one above, and the terms
which contain no other test function are subtracted (`Quantity.limit`). In the limit D3 of statement
D12 gives a formula for the anomaly for the wall (`step_variation`). The vector field
`η_Y(g₀, g₁, δ)` is the value for `e = ½` and `∂e = 0` of the one of D12 for these couplings
(`eta`). The interactions are determined by the formula, because test fields separate the two half
spaces and the wall (`separate`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul Operator.PairingData OddExtension Filter Topology
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t : ℕ} {P : Parameters R} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

/-- **The three couplings define a perturbative theory**: `g₀` below the wall, `g₁` above it and `δ`
on it. On all test fields there is one effective action `W L` for each scale `L > 0`, which tends to
the integral of the couplings as `L → 0`: the integral of `g₀` over the half space below the wall,
plus the integral of `g₁` over the half space above it, plus the integral of `δ` over the wall. For
every presentation of the couplings it is the limit of the regulated sums over the connected graphs
with fewer than `N` vertices, if `N` is large enough, with the signs of Wick's theorem and without
counterterms, and the left side of the regulated master equation tends to zero. Convergence of
elements of `Response σ R` means here that their images under all linear maps to topological vector
spaces converge. -/
def IsTheory (g₀ g₁ : G.SpaceAt P (h+0+(t+1))) (δ : FiniteCoupling G A P) : Prop :=
  ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J),
    ∃ W : ℝ → Response σ R,
      (∀ {M : Type} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
        [ContinuousSMul ℂ M] (p : Response σ R →ₗ[ℂ] M),
        Tendsto (fun L => p (W L)) (𝓝[>] 0) (𝓝 (p ((G.sideIntegral φ false).rTensor R g₀.val +
          (G.sideIntegral φ true).rTensor R g₁.val + (integral G.odd A φ ψ).rTensor R δ.val)))) ∧
      ∀ (B₀ : Presentation G P (h+0+(t+1)) g₀) (B₁ : Presentation G P (h+0+(t+1)) g₁)
        (y : Family (Label ι κ 0) h R), Presents G A P y δ.val → ∃ N₀, ∀ N ≥ N₀, ∀ L : ℝ, 0 < L →
        ∀ {M : Type} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
          [ContinuousSMul ℂ M] (p : Response σ R →ₗ[ℂ] M),
          Tendsto (fun ε => p (regulated φ ψ P.hbar
              ((Family.ofPresentation B₀).add (.ofPresentation B₁)) (sides _ _) y N ε L)) (𝓝[>] 0)
            (𝓝 (p (W L))) ∧
          Tendsto (fun ε => p (regulatedAnomaly φ ψ P.hbar
              ((Family.ofPresentation B₀).add (.ofPresentation B₁)) (sides _ _) y N ε L)) (𝓝[>] 0)
            (𝓝 0)

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
  {g₀ g₁ : G.SpaceAt P (h+0+(t+1))} {δ : FiniteCoupling G A P}

include hG hA hd

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
/-- **The master equation and the vector field.** The anomaly vanishes on all test fields and at all
scales if and only if the three couplings are a zero of the vector field. By `consistency_one_scale`
one scale is enough. -/
theorem consistency : (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (L : ℝ), 0 < L →
      effectiveAnomaly g₀ g₁ δ φ ψ L = 0) ↔
    bulkEta hG (dim_pos one_pos) g₀ = 0 ∧ bulkEta hG (dim_pos one_pos) g₁ = 0 ∧
      eta hd g₀ g₁ δ = 0 := by
  constructor
  · intro H
    have h1 := eta_unique hG hA hd (g₀ := g₀) (g₁ := g₁) (δ := δ) (z₀ := 0) (z₁ := 0) (w := 0)
      fun φ ψ L hL => by
        rw [H φ ψ L hL, coeff_shiftedAction_zero hG hA hd φ ψ g₀ g₁ δ hL, neg_zero]
    exact ⟨h1.1.symm, h1.2.1.symm, h1.2.2.symm⟩
  · rintro ⟨h0, h1, h2⟩ σ J _ _ _ φ ψ L hL
    rw [anomaly_variation hG hA hd φ ψ g₀ g₁ δ hL, h0, h1, h2,
      coeff_shiftedAction_zero hG hA hd φ ψ g₀ g₁ δ hL, neg_zero]

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
/-- **The existence theorem for a wall between different couplings.** The bulk couplings `g₀` below
the wall and `g₁` above it and the coupling `δ` on the wall define a perturbative theory if and only
if each of the bulk couplings is a zero of the eta function, and the vector field on the coupling of
the wall is zero. -/
theorem isTheory_iff : IsTheory g₀ g₁ δ ↔
    bulkEta hG (dim_pos one_pos) g₀ = 0 ∧ bulkEta hG (dim_pos one_pos) g₁ = 0 ∧
      eta hd g₀ g₁ δ = 0 := by
  rw [← consistency hG hA hd]
  constructor
  · intro h0 σ J _ _ _ φ ψ L hL
    obtain ⟨B₀⟩ := presentation_exists G P _ g₀
    obtain ⟨B₁⟩ := presentation_exists G P _ g₁
    obtain ⟨y, hy⟩ := δ.prop
    obtain ⟨W, -, hW⟩ := h0 φ ψ
    obtain ⟨N, hN⟩ := hW B₀ B₁ y hy
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun p => ?_
    rw [anomaly_eq hG hA hd φ ψ B₀ B₁ hy (le_max_right N _) hL]
    exact tendsto_nhds_unique (tendsto_regulatedAnomaly φ ψ P.hbar _ _ y hd _ hL p)
      (hN _ (le_max_left _ _) L hL p).2
  · intro h0 σ J _ _ _ φ ψ
    refine ⟨effectiveAction g₀ g₁ δ φ ψ, fun p => effectiveAction_small hd g₀ g₁ δ φ ψ p,
      fun B₀ B₁ y hy => ⟨Finite.vertexBound P ((Family.ofPresentation B₀).add (.ofPresentation B₁)),
        fun N hN L hL => fun p => ⟨?_, ?_⟩⟩⟩
    · rw [action_eq hG hA hd φ ψ B₀ B₁ hy hN hL]
      exact tendsto_regulated φ ψ P.hbar _ _ y hd N hL p
    · have h1 := tendsto_regulatedAnomaly φ ψ P.hbar
        ((Family.ofPresentation B₀).add (.ofPresentation B₁)) (sides _ _) y hd N hL p
      rwa [← anomaly_eq hG hA hd φ ψ B₀ B₁ hy hN hL, h0 φ ψ L hL, map_zero] at h1

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
/-- **A bulk coupling on one side of the wall only.** For `g₀ = 0` there is no vertex below the
wall, and two equations are left. -/
theorem isTheory_above : IsTheory 0 g₁ δ ↔
    bulkEta hG (dim_pos one_pos) g₁ = 0 ∧ eta hd 0 g₁ δ = 0 := by
  rw [isTheory_iff hG hA hd]
  exact and_iff_right (Deformation.eta_origin _ hG _)

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
/-- **For the same bulk coupling on the two sides** the definition agrees with the one of statement
D12. -/
theorem isTheory_same (g : G.SpaceAt P (h+0+(t+1))) :
    IsTheory g g δ ↔ FiniteCoupling.IsTheory (r := 0) (s := 1) g δ := by
  rw [isTheory_iff hG hA hd, FiniteCoupling.isTheory_iff hG hA hd one_pos, eta_same hG hA hd]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨h1.1, h1⟩⟩

end HTProof.Pairing.Defect.Intrinsic.Wall
end
