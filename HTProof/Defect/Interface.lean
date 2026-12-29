module

public import HTProof.Defect.Theory
public import HTProof.Fields.Wall.JumpingTerms
public import HTProof.Fields.Wall.OneScale

/-!
# An interface between two couplings of the same bulk fields: the main theorems

Layer D, for statement D13 of `SPEC.md`, section 7. The bulk is `X = ℂ^h × ℝ^(t+1)`, and the
interface `Y = ℂ^h × ℝ^t`, `h+t > 0`, is where the last real coordinate `u` is zero. The free fields
are defined on all of `X`. The coupling of the bulk depends on the position: it is `g₀` for `u < 0`
and `g₁` for `u > 0`. Both have coefficients in the nilpotent ideal of the parameters, so the jump
is perturbative. The coupling `δ` on the interface is as in `Defect/Theory.lean`. An example is
`GaugeInterface.lean` in the folder `Examples`: a gauge theory with chiral matter on the interface,
at which the level jumps.

* `solution_iff`, `solution_iff_theory`: the three couplings define a theory if and only if

    `η(g₀) = 0`, `η(g₁) = 0` and `η_Y(g₀, g₁, δ) = 0`,

  and this is equivalent to the master equation on all test fields at one scale. `offShell` is about
  all couplings: limits without counterterms, and the anomaly as the derivative of the effective
  action along the vector field, which squares to zero.
* `solution_same`: for `g₀ = g₁` these are the theories of `Defect/Theory.lean`.
* **Anomaly inflow** (`eta_inflow`, `solution_iff_inflow`). Let the couplings `g₀` and `g₁` differ
  by terms in fields which are not paired with each other, and let `δ` contain only such fields of
  the bulk. Let every term of `g₀` contain at most one other field, for example one momentum. Then

    `η_Y(g₀, g₁, δ) = (-1)^(h+t) (g₁ - g₀)|_Y + η_Y(g₀, δ)`.

  So **a jump of the coupling of the bulk cancels the anomaly** `η_Y(g₀, δ)` of the fields on the
  interface if and only if its restriction to `Y` is `(-1)^(h+t+1)` times this anomaly. Examples are
  the jump of the level of a Chern–Simons theory at an interface with chiral matter, and the
  factorization of the difference of two superpotentials.
* `solution_jump_iff`: the criterion for densities. Let the density `F` of the bulk be linear in the
  momenta and define a theory, and let `O₀` and `O₁` be densities without momenta. The couplings
  `F ⊗ x + O₀ ⊗ k` for `u < 0`, `F ⊗ x + O₁ ⊗ k` for `u > 0` and `δ`, without momenta of the bulk,
  are a solution if and only if `[𝒬 O₀] ⊗ x k = [𝒬 O₁] ⊗ x k = 0` and
  `(-1)^(h+t) [(O₁ - O₀)|_Y] ⊗ k + η_Y(F ⊗ x, δ) = 0`.

The jump enters through Stokes' theorem. The step functions of `u` are not differentiated, and the
boundary terms at `u = 0` of the total derivatives in the bulk are the contributions of the jump.

Only the coupling is different on the two sides. The free fields are the same, and the propagators
cross the interface. Theories with different fields on the two sides and boundary conditions are not
covered here, and neither are interfaces at which the fields of the bulk jump. For couplings which
depend on the position in another way see `Defect/Background.lean`.

**Sources.** That an interaction of the bulk gives an anomaly at a boundary which is linear in it is
explained by Gaiotto–Kulp–Wu (arXiv:2403.13049, section "Generalizations to Boundaries and Beyond").
For webs in two dimensions the analogue of the three equations is in Gaiotto–Moore–Witten
(arXiv:1506.04087, section 6.1). For anomaly inflow see Green–Harvey–Moore (hep-th/9605033, section
1) and the paper of Callan and Harvey cited there, and for the jump of a level the sources in
`Examples/GaugeInterface.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Defect.Interface

open HTProof.Pairing Operator Filter Topology OddExtension
open HTProof.Pairing.Defect (dim_pos Presentation)
open HTProof.Pairing.Defect.Intrinsic
open scoped TensorProduct Classical

/-- The equation `x = (-1)^(n+1) y` is equivalent to `(-1)^n x + y = 0`. -/
private theorem eq_sign_smul_iff {M : Type} [AddCommGroup M] [Module ℂ M] {n : ℕ} {x y : M} :
    x = (-1 : ℂ)^(n+1) • y ↔ (-1 : ℂ)^n • x + y = 0 := by
  have h3 : (-1 : ℂ)^n * (-1 : ℂ)^n = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  constructor
  · rintro rfl
    rw [smul_smul, pow_succ, ← mul_assoc, h3, one_mul, neg_one_smul, neg_add_cancel]
  · intro h
    rw [pow_succ, mul_neg_one, neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h, smul_smul, h3,
      one_smul]

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t : ℕ}
  (G : PairingData ι (h+0) (t+1)) (A : PairingData κ h t) (hd : 0 < h+t)
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (P : Parameters R)
  (g₀ g₁ : G.SpaceAt P (h+0+(t+1))) (δ : FiniteCoupling G A P)

/-- **The vector field on the coupling of the interface**, `η_Y(g₀, g₁, δ)`. -/
abbrev interfaceEta : (defectTheory G A).SpaceAt P (h+t+1) := Wall.eta hd g₀ g₁ δ

/-- **The master equation at the scale `L`**: the anomaly of the effective action is zero on all
test fields `φ` in the bulk and `ψ` on the interface. -/
def Master (L : ℝ) : Prop :=
  ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd (h+0) (t+1) σ J)
    (ψ : TestField A.odd h t σ J), Wall.effectiveAnomaly g₀ g₁ δ φ ψ L = 0

/-- Statements D1 to D3 for an interface, before imposing any equation. The components of D1 in the
bulk are `Bulk.OffShell.square` for `g₀` and for `g₁`. -/
structure OffShell : Prop where
  /-- D1, the component on the interface. -/
  square : (coeff P.parity).lTensor _ (Wall.eta (P := P.extend) hd
    (G.shiftCoupling P g₀ (bulkEta hG (dim_pos one_pos) g₀))
    (G.shiftCoupling P g₁ (bulkEta hG (dim_pos one_pos) g₁))
    (δ.shift (interfaceEta G A hd P g₀ g₁ δ))).val = 0
  /-- D2. For `L → 0` the effective action tends to the integral of `g₀` over `u < 0`, plus the
  integral of `g₁` over `u > 0`, plus the integral of `δ` over the interface. -/
  smallScale : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) {M : Type}
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul ℂ M] (p : Response σ R →ₗ[ℂ] M),
    Tendsto (fun L => p (Wall.effectiveAction g₀ g₁ δ φ ψ L)) (𝓝[>] 0)
      (𝓝 (p ((G.sideIntegral φ false).rTensor R g₀.val + (G.sideIntegral φ true).rTensor R g₁.val +
        (integral G.odd A φ ψ).rTensor R δ.val)))
  /-- D2 and D3. The regulated sums and their anomalies converge for `ε → 0`, for any words which
  present the couplings. -/
  limits : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) {M : Type}
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul ℂ M] (p : Response σ R →ₗ[ℂ] M) (B₀ : Presentation G P (h+0+(t+1)) g₀)
    (B₁ : Presentation G P (h+0+(t+1)) g₁) (y : Family (Label ι κ 0) h R), Presents G A P y δ.val →
    ∀ N ≥ Finite.vertexBound P ((Family.ofPresentation B₀).add (.ofPresentation B₁)),
    ∀ L : ℝ, 0 < L →
    Tendsto (fun ε => p (Wall.regulated φ ψ P.hbar ((Family.ofPresentation B₀).add
      (.ofPresentation B₁)) (Wall.sides _ _) y N ε L)) (𝓝[>] 0)
        (𝓝 (p (Wall.effectiveAction g₀ g₁ δ φ ψ L))) ∧
    Tendsto (fun ε => p (Wall.regulatedAnomaly φ ψ P.hbar ((Family.ofPresentation B₀).add
      (.ofPresentation B₁)) (Wall.sides _ _) y N ε L)) (𝓝[>] 0)
        (𝓝 (p (Wall.effectiveAnomaly g₀ g₁ δ φ ψ L)))
  /-- D3. The anomaly is minus the coefficient of `θ` on the right in the action at the couplings
  shifted by `θ` times the vector field. -/
  ward : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (L : ℝ), 0 < L →
    Wall.effectiveAnomaly g₀ g₁ δ φ ψ L = -(coeff P.parity).lTensor _
      (Wall.shiftedAction g₀ g₁ δ φ ψ (bulkEta hG (dim_pos one_pos) g₀)
        (bulkEta hG (dim_pos one_pos) g₁) (interfaceEta G A hd P g₀ g₁ δ) L)

include hA in
/-- D1 to D3 hold for all couplings. -/
theorem offShell : OffShell G A hd hG P g₀ g₁ δ where
  square := Wall.square_zero hG hA hd g₀ g₁ δ
  smallScale φ ψ _ _ _ _ _ _ p := Wall.effectiveAction_small hd g₀ g₁ δ φ ψ p
  limits φ ψ _ _ _ _ _ _ p B₀ B₁ y hy N hN L hL := by
    rw [Wall.action_eq hG hA hd φ ψ B₀ B₁ hy hN hL, Wall.anomaly_eq hG hA hd φ ψ B₀ B₁ hy hN hL]
    exact ⟨Wall.tendsto_regulated φ ψ P.hbar _ _ y hd N hL p,
      Wall.tendsto_regulatedAnomaly φ ψ P.hbar _ _ y hd N hL p⟩
  ward φ ψ _ hL := Wall.anomaly_variation hG hA hd φ ψ g₀ g₁ δ hL

/-- **An interface needs three equations**: one for the bulk on each side, and one on the
interface. -/
structure Solution : Prop where
  /-- The coupling for `u < 0` is a zero of eta. -/
  below : G.eta (dim_pos one_pos) hG (Bulk.signed (h+0) (t+1) P) g₀ = 0
  /-- The coupling for `u > 0` is a zero of eta. -/
  above : G.eta (dim_pos one_pos) hG (Bulk.signed (h+0) (t+1) P) g₁ = 0
  /-- The vector field on the coupling of the interface is zero. -/
  interface : interfaceEta G A hd P g₀ g₁ δ = 0

/-- Three couplings which satisfy the three equations are a solution. -/
theorem solve (e₀ : G.eta (dim_pos one_pos) hG (Bulk.signed (h+0) (t+1) P) g₀ = 0)
    (e₁ : G.eta (dim_pos one_pos) hG (Bulk.signed (h+0) (t+1) P) g₁ = 0)
    (e₂ : interfaceEta G A hd P g₀ g₁ δ = 0) : Solution G A hd hG P g₀ g₁ δ := ⟨e₀, e₁, e₂⟩

include hA

/-- D4. The master equation on all test fields at a *single* scale is equivalent to the three
equations. -/
theorem solution_iff (L : ℝ) (hL : 0 < L) :
    Solution G A hd hG P g₀ g₁ δ ↔ Master G A P g₀ g₁ δ L :=
  Iff.trans ⟨fun s => ⟨s.below, s.above, s.interface⟩, fun s => ⟨s.1, s.2.1, s.2.2⟩⟩
    ((Wall.consistency_one_scale hG hA hd hL g₀ g₁ δ).symm.trans
      ⟨fun H _ _ _ _ _ φ ψ => H φ ψ, fun H _ _ _ _ _ φ ψ => H φ ψ⟩)

/-- **The existence theorem.** The three couplings define a perturbative theory (`Wall.IsTheory`) if
and only if they solve the three equations. -/
theorem solution_iff_theory :
    Solution G A hd hG P g₀ g₁ δ ↔ Wall.IsTheory g₀ g₁ δ :=
  Iff.trans ⟨fun s => ⟨s.below, s.above, s.interface⟩, fun s => ⟨s.1, s.2.1, s.2.2⟩⟩
    (Wall.isTheory_iff hG hA hd).symm

/-- **The same coupling on the two sides**: these are the theories of `Defect/Theory.lean`. -/
theorem solution_same (g : G.SpaceAt P (h+0+(t+1))) :
    Solution G A hd hG P g g δ ↔ Defect.Solution G A hd one_pos hG P g δ := by
  rw [solution_iff_theory G A hd hG hA, Wall.isTheory_same hG hA hd,
    Defect.solution_iff_theory G A hd one_pos hG hA]

namespace Solution

variable {G A hd hG P g₀ g₁ δ} (S : Solution G A hd hG P g₀ g₁ δ)

include S

/-- The three couplings define a perturbative theory. -/
theorem theory : Wall.IsTheory g₀ g₁ δ := (solution_iff_theory G A hd hG hA P g₀ g₁ δ).mp S

/-- The master equation holds at every scale. -/
theorem master (L : ℝ) (hL : 0 < L) : Master G A P g₀ g₁ δ L :=
  (solution_iff G A hd hG hA P g₀ g₁ δ L hL).mp S

end Solution

section Inflow

variable {G A P g₀ g₁ δ} {U : Set ι} (hU : ∀ i ∈ U, ∀ j ∈ U, G.pair i j = 0)
  (hδ : LettersFrom U δ) (h₀ : g₀.val ∈ smallSpan G P (Wall.wordsNear U (h+0)))
  (h₁ : g₁.val - g₀.val ∈ smallSpan G P (Wall.wordsFrom U (h+0)))

include hG hU hδ h₀ h₁

/-- **Anomaly inflow.** Let `U` be a set of fields of the bulk which are not paired with each other,
let every term of `g₀` contain at most one field which is not in `U`, and let the jump `g₁ - g₀` and
the coupling `δ` contain only fields of the bulk from `U`. Then the vector field on the interface is
`(-1)^(h+t)` times the restriction of the jump, plus the vector field for the coupling `g₀` on both
sides. -/
theorem eta_inflow : (interfaceEta G A hd P g₀ g₁ δ).val =
    (-1 : ℂ)^(h+t) • (Wall.restrictClass G A).rTensor R (g₁.val - g₀.val) +
      (defectEta G A hd one_pos P g₀ δ).val :=
  Wall.eta_difference hG hA hd hU hδ h₀ h₁

/-- **A jump of the coupling of the bulk cancels an anomaly on the interface** if and only if its
restriction is `(-1)^(h+t+1)` times this anomaly. -/
theorem solution_iff_inflow : Solution G A hd hG P g₀ g₁ δ ↔
    G.eta (dim_pos one_pos) hG (Bulk.signed (h+0) (t+1) P) g₀ = 0 ∧
      G.eta (dim_pos one_pos) hG (Bulk.signed (h+0) (t+1) P) g₁ = 0 ∧
        (Wall.restrictClass G A).rTensor R (g₁.val - g₀.val) =
          (-1 : ℂ)^(h+t+1) • (defectEta G A hd one_pos P g₀ δ).val := by
  have h2 := eta_inflow hd hG hA hU hδ h₀ h₁
  constructor
  · intro S
    exact ⟨S.below, S.above, eq_sign_smul_iff.mpr (h2.symm.trans (by rw [S.interface]; rfl))⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, b, Subtype.ext (h2.trans (eq_sign_smul_iff.mp c))⟩

end Inflow

section Jump

open HTProof.Pairing.Defect.Intrinsic.Wall (jumpCoupling)

variable {κ' : Type} [Fintype κ'] {q : κ' → Bool} (D : MomentumData (h+0) (t+1) q)
  (hF : (cotangent (h+0) (t+1) q).Consistent D.density)
  {O₀ O₁ : Alg (cotangentOdd (h+0) (t+1) q) (h+0)}
  (hO₀ : O₀ ∈ baseJets (h+0) (t+1) q) (hO₁ : O₁ ∈ baseJets (h+0) (t+1) q)
  (p₀ : Homogeneous (cotangentOdd (h+0) (t+1) q) (h+0+(t+1)) O₀)
  (p₁ : Homogeneous (cotangentOdd (h+0) (t+1) q) (h+0+(t+1)) O₁) {P} {x k : R}
  (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hk : k ∈ P.ideal) (hk' : P.parity k = k)

include hF hO₀ hO₁ in
/-- **An interface at which a term of the bulk without momenta jumps.** Let the density `F` be
linear in the momenta and define a theory, with the BRST charge `𝒬`. Let `O₀` and `O₁` be densities
without momenta, and let `x` and `k` be small even parameters, for example two independent ones. The
coupling of the bulk is `F ⊗ x + O₀ ⊗ k` for `u < 0` and `F ⊗ x + O₁ ⊗ k` for `u > 0`. Let the
coupling `δ` on the interface contain no momenta of the bulk. These couplings are a solution if and
only if `[𝒬 O₀] ⊗ x k = 0`, `[𝒬 O₁] ⊗ x k = 0` and
`(-1)^(h+t) [(O₁ - O₀)|_Y] ⊗ k + η_Y(F ⊗ x, δ) = 0`. -/
theorem solution_jump_iff {δ : FiniteCoupling (cotangent (h+0) (t+1) q) A P}
    (hδ : LettersFrom (Set.range Sum.inl) δ) :
    Solution (cotangent (h+0) (t+1) q) A hd (cotangent_compatible _ _ _) P
      (jumpCoupling D hx hx' hk hk' p₀) (jumpCoupling D hx hx' hk hk' p₁) δ ↔
    (cotangent (h+0) (t+1) q).localClass (D.charge O₀) ⊗ₜ[ℂ] (x * k) = 0 ∧
    (cotangent (h+0) (t+1) q).localClass (D.charge O₁) ⊗ₜ[ℂ] (x * k) = 0 ∧
    (-1 : ℂ)^(h+t) • (defectTheory (cotangent (h+0) (t+1) q) A).localClass
      (restrictOp _ A (O₁ - O₀)) ⊗ₜ[ℂ] k +
        (defectEta (cotangent (h+0) (t+1) q) A hd one_pos P
          ((cotangent (h+0) (t+1) q).coupling P hF.homogeneous hx hx') δ).val = 0 :=
  (solution_iff_theory _ A hd _ hA P _ _ δ).trans
    (Wall.isTheory_jump_iff D hO₀ hO₁ p₀ p₁ hx hx' hk hk' hA hd (D.closed_of_consistent hF).1
      (D.closed_of_consistent hF).2 hδ)

end Jump

end HTProof.Defect.Interface
end
