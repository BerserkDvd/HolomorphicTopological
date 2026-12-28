module

public import HTProof.Fields.Wall.EvaluatedField

/-!
# The vector field on the coupling of a wall

Layer F, D1 and D3 for a wall, for statement D13 of `SPEC.md`. The bulk coupling is `g₀` below the
wall and `g₁` above it, and `δ` is the coupling on the wall. The vector field has the components
`η(g₀)`, `η(g₁)` and `η_Y(g₀, g₁, δ)`, which is `eta` here.

* `anomaly_variation` (D3): the anomaly is minus the coefficient of a new odd parameter `θ` in the
  action for the couplings `g₀ + θ η(g₀)`, `g₁ + θ η(g₁)` and `δ + θ η_Y(g₀, g₁, δ)`, where `θ` is
  written on the right of its coefficient. This is the coefficient for `θ` on the left because the
  action is even, which is not a theorem here.
* `eta_unique`: these are the only three interactions with coefficients which have this property for
  all test fields and all scales. As local operators they are determined only up to total
  derivatives and constants.
* `effectiveAnomaly_small`: for `L → 0` the anomaly tends to the sum of the integrals of `η(g₀)`,
  `η(g₁)` and `η_Y(g₀, g₁, δ)` over the two half spaces and the wall, with signs.
* `eta_of_jump`: it can be computed from any couplings of the theory with the additional letters `e`
  and `f` which have the given couplings as their values, for any mean value and any jump of `e`. In
  the definition the mean value is `1/2` and the jump is one (`eta_of_step`), and for the mean value
  zero a remaining letter `e` is zero (`eta_of_step_at`).
* `eta_same`: for `g₀ = g₁ = g` it is the vector field `η_Y(g, δ)` of statement D12.
* `square_zero` (D1): the vector field with the three components squares to zero. This is the
  component on the wall, and the components in the bulk are in `Intrinsic.square_zero`.
* `eta_eq` computes `eta` as a sum over graphs from any presentations of the couplings.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul Operator.PairingData OddExtension Filter Topology
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t : ℕ} {P : Parameters R} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

/-- **The vector field on the coupling of the wall.** Let `e` be an even letter which is `0` below
the wall and `1` above it, and let `f` be its conjugate, with the source `(-1)^(h+t) f` on the wall.
Statement D12 gives a vector field for the bulk coupling `g₀ + e (g₁ - g₀)` and the coupling
`δ + (-1)^(h+t) f` on the wall. It is an interaction with letters `e`. Its value for `e = 1/2` and
`∂e = 0` is `eta g₀ g₁ δ`. -/
def eta (hd : 0 < h+t) (g₀ g₁ : G.SpaceAt P (h+0+(t+1))) (δ : FiniteCoupling G A P) :
    (theory G.odd A 0).SpaceAt P (h+t+1) := (stepCoupling g₀ g₁ δ).wallEtaAt hd 1 (1/2)

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
  (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J)
  (g₀ g₁ : G.SpaceAt P (h+0+(t+1))) (δ : FiniteCoupling G A P) {L : ℝ} (hL : 0 < L)

include hG hA hd

include hL in
/-- **D3 for a wall.** The anomaly of the effective action is its variation along the vector field.
It is minus the coefficient of `θ` in the shifted action, where `θ` stands to the right of its
coefficient. This is the coefficient for `θ` on the left because the action is even, which is not a
theorem here. -/
theorem anomaly_variation : effectiveAnomaly g₀ g₁ δ φ ψ L =
    -(coeff P.parity).lTensor _ (shiftedAction g₀ g₁ δ φ ψ (bulkEta hG (dim_pos one_pos) g₀)
      (bulkEta hG (dim_pos one_pos) g₁) (eta hd g₀ g₁ δ) L) := by
  have h1 := (stepCoupling g₀ g₁ δ).jump_variation hG hA hd φ ψ (1/2) 1 hL
  rwa [sub_self, add_halves, stepCoupling_below, stepCoupling_above, stepCoupling_wall] at h1

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
variable {g₀ g₁ δ} in
/-- **The vector field is unique.** It is the only triple of interactions with coefficients which
gives the anomaly as in `anomaly_variation` for all test fields and all scales. -/
theorem eta_unique {z₀ z₁ : G.SpaceAt P (h+0+(t+1)+1)} {w : (theory G.odd A 0).SpaceAt P (h+t+1)}
    (H : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (L : ℝ), 0 < L →
      effectiveAnomaly g₀ g₁ δ φ ψ L =
        -(coeff P.parity).lTensor _ (shiftedAction g₀ g₁ δ φ ψ z₀ z₁ w L)) :
    z₀ = bulkEta hG (dim_pos one_pos) g₀ ∧ z₁ = bulkEta hG (dim_pos one_pos) g₁ ∧
      w = eta hd g₀ g₁ δ :=
  shift_unique hd g₀ g₁ δ fun φ ψ L hL =>
    neg_inj.mp ((H φ ψ L hL).symm.trans (anomaly_variation hG hA hd φ ψ g₀ g₁ δ hL))

/-- **The vector field is the anomaly at small scales.** Let `d = h+t+1` be the dimension of the
bulk. For `L → 0` the anomaly tends to `(-1)^d (A₀ + A₁) + (-1)^(d-1) A_Y`, where `A₀` is the
integral of `η(g₀)` over the half space below the wall, `A₁` the integral of `η(g₁)` over the half
space above it and `A_Y` the integral of `η_Y(g₀, g₁, δ)` over the wall. -/
theorem effectiveAnomaly_small {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℂ W] (p : Response σ R →ₗ[ℂ] W) :
    Tendsto (fun L => p (effectiveAnomaly g₀ g₁ δ φ ψ L)) (𝓝[>] 0)
      (𝓝 (p ((-1 : ℂ)^(h+t+1) •
          ((G.sideIntegral φ false).rTensor R (bulkEta hG (dim_pos one_pos) g₀).val +
            (G.sideIntegral φ true).rTensor R (bulkEta hG (dim_pos one_pos) g₁).val) +
        (-1 : ℂ)^(h+t) • (integral G.odd A φ ψ).rTensor R (eta hd g₀ g₁ δ).val))) := by
  have h1 := coeff_shiftedAction_small hd g₀ g₁ δ φ ψ (bulkEta hG (dim_pos one_pos) g₀)
    (bulkEta hG (dim_pos one_pos) g₁) (eta hd g₀ g₁ δ) (-p)
  refine (h1.congr' ?_).trans_eq (congrArg 𝓝 ?_)
  · filter_upwards [self_mem_nhdsWithin] with L hL
    rw [anomaly_variation hG hA hd φ ψ g₀ g₁ δ hL, map_neg]
    rfl
  · rw [LinearMap.neg_apply, ← map_neg]
    refine congrArg p ?_
    have h2 : (-1 : ℂ)^(h+0+(t+1)+1) = (-1)^(h+t) := by
      rw [show h+0+(t+1)+1 = h+t+2 by omega, pow_add, neg_one_sq, mul_one]
    rw [h2, pow_succ]
    module

/-- **The vector field from the theory with the additional letters.** Let the source make `e` jump
by `j`. The vector field on the coupling of a wall can be computed from every coupling of the theory
with the additional letters which has the given values for `e = m - j/2` and `e = m + j/2` in the
bulk and for `e = m` on the wall. -/
theorem eta_of_jump (X : StepCoupling G A P) (m j : ℂ) : X.wallEtaAt hd j m =
    eta hd (X.bulkAt (m - j/2)) (X.bulkAt (m + j/2)) (X.wallAt m) :=
  (eta_unique hG hA hd fun φ ψ _ hL => X.jump_variation hG hA hd φ ψ m j hL).2.2

/-- The vector field from couplings of the theory with the additional letters, for the jump one and
the mean value `z` of `e`. For `z = 0` all letters `e` have to be contracted, because the remaining
letters `e` are zero. -/
theorem eta_of_step_at (X : StepCoupling G A P) (z : ℂ) :
    X.wallEtaAt hd 1 z = eta hd (X.bulkAt (z - 1/2)) (X.bulkAt (z + 1/2)) (X.wallAt z) :=
  eta_of_jump hG hA hd X z 1

/-- The vector field from couplings of the theory with the additional letters, if `e` is zero below
the wall and one above it. -/
theorem eta_of_step (X : StepCoupling G A P) :
    X.wallEtaAt hd 1 (1/2) = eta hd (X.bulkAt 0) (X.bulkAt 1) (X.wallAt (1/2)) := by
  simpa only [sub_self, add_halves] using eta_of_jump hG hA hd X (1/2) 1

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
/-- **For the same bulk coupling on the two sides** the vector field is the one of statement D12. -/
theorem eta_same (g : G.SpaceAt P (h+0+(t+1))) :
    eta hd g g δ = FiniteCoupling.eta hd one_pos g δ := by
  refine (eta_unique hG hA hd (z₀ := bulkEta hG (dim_pos one_pos) g)
    (z₁ := bulkEta hG (dim_pos one_pos) g) fun {σ J} _ _ _ φ ψ L hL => ?_).2.2.symm
  rw [anomaly_same hG hA hd φ ψ g δ hL, shiftedAction, action_same hG hA hd φ ψ _ _ hL]
  exact Quantity.coupling_variation φ ψ hG hA hd one_pos g δ hL

/-- **D1 for a wall.** The vector field squares to zero. This is the component on the wall. The
components in the bulk do not depend on `δ`, and for them see `Intrinsic.square_zero`. -/
theorem square_zero : (coeff P.parity).lTensor _
    (eta (P := P.extend) hd (G.shiftCoupling P g₀ (bulkEta hG (dim_pos one_pos) g₀))
      (G.shiftCoupling P g₁ (bulkEta hG (dim_pos one_pos) g₁))
        (δ.shift (eta hd g₀ g₁ δ))).val = 0 := by
  let X := stepCoupling g₀ g₁ δ
  obtain ⟨Y, h1, h2⟩ := X.exists_shifted hG hA hd 1
  have h3 := eta_of_step hG hA hd Y
  rw [StepCoupling.shifted_bulkAt h1, StepCoupling.shifted_bulkAt h1,
    StepCoupling.shifted_wallAt h2, X.bulkEtaAt_eq hG hA hd, X.bulkEtaAt_eq hG hA hd,
    show X.bulkAt 0 = g₀ from stepCoupling_below g₀ g₁ δ,
    show X.bulkAt 1 = g₁ from stepCoupling_above g₀ g₁ δ,
    show X.wallAt (1/2) = δ from stepCoupling_wall g₀ g₁ δ _] at h3
  have h4 : (coeff P.parity).lTensor _ (Y.wallEta hd 1).val = 0 := by
    rw [StepCoupling.wallEta, h1, h2]
    exact FiniteCoupling.square_zero (PairingData.withStep_compatible hG) hA hd one_pos _ _
  refine (congrArg (fun x => (coeff P.parity).lTensor _ x.val) h3.symm).trans ?_
  exact (coeff_rTensor _ _ _).trans ((congrArg _ h4).trans (map_zero _))

omit hG in
/-- The vector field on the wall of couplings without words with only letters `e`, computed from the
words of the couplings. -/
theorem StepCoupling.wallEta_eq (X : StepCoupling G A P) (h0 : X.bulkPure.value G.withStep = 0)
    (h1 : X.wallPure.value (theory G.withStep.odd A 0) = 0) (j : ℂ) {N : ℕ}
    (hN : Finite.vertexBound P (bulkLift X.bulkWords) ≤ N) : (X.wallEta hd j).val =
      Finite.eta (G := G.withStep) (A := A) P.hbar (bulkLift X.bulkWords) (X.wallCoreFamily j) hd
        one_pos N :=
  FiniteCoupling.eta_eq hA hd one_pos (Family.presentation X.bulk_homogeneous X.bulk_small
    (X.bulk_value h0)) (X.wallCore_presents_wall h1 j) hN

/-- **The vector field as a sum over graphs**, from any presentations of the couplings: the value
for `e = 1/2` of the sum of statement D12 for the words of `g₀ - e g₀ + e g₁` and for the words of
`δ` together with the source. -/
theorem eta_eq (B₀ : Presentation G P (h+0+(t+1)) g₀) (B₁ : Presentation G P (h+0+(t+1)) g₁)
    {y : Family (Label ι κ 0) h R} (hy : Presents G A P y δ.val) {N : ℕ}
    (hN : Finite.vertexBound P
      (bulkLift (steps (.ofPresentation B₀) (.ofPresentation B₁))) ≤ N) :
    (eta hd g₀ g₁ δ).val = ((wallLabels G A).evaluate (1/2)).rTensor R
      (Finite.eta (G := G.withStep) (A := A) P.hbar
        (bulkLift (steps (.ofPresentation B₀) (.ofPresentation B₁)))
        ((wallLift (.plain y)).add (source ι κ R h t 1)) hd one_pos N) := by
  have hb := wallFamilies B₀ B₁ hy
  have h1 := eta_of_step hG hA hd hb.stepCoupling
  rw [hb.below B₀.presents, hb.above B₁.presents, hb.onWall hy.value_eq] at h1
  rw [← h1]
  exact congrArg _ (hb.stepCoupling.wallEta_eq hA hd (noWords_value _) (noWords_value _) 1 hN)

end HTProof.Pairing.Defect.Intrinsic.Wall
end
