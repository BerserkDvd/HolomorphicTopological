module

public import HTProof.Fields.Wall.Independence

/-!
# The action for a wall as a function of the couplings

Layer F, for statement D13 of `SPEC.md`. The bulk couplings `g₀` below the wall and `g₁` above it
and the coupling `δ` on the wall determine the action (`effectiveAction`) and its anomaly
(`effectiveAnomaly`). Both are defined here with chosen words which present the couplings. By
`action_eq` and `anomaly_eq` other words give the same sums over graphs. For `g₀ = g₁` they are the
action and the anomaly of statement D12 (`action_same`, `anomaly_same`).

Let `X` be couplings of the theory with the additional letters `e` and `f`. If `e` has the mean
value `m` and the jump `j`, the sums for a wall with the words of `X` are the action and the anomaly
for the values of `X` at `e = m - j/2` below the wall, at `e = m + j/2` above it and at `e = m` on
it (`Quantity.effective_jump`). For the step function `e`, which is zero below the wall and one
above it, these are the values at `0`, `1` and `1/2` (`Quantity.effective_step`). If `e` is
constant, the values on the two sides are equal, and the sums are those of statement D12.

As in `WallSums.lean` the action and the anomaly are treated together: for `q : Quantity` the sum
`q.effective` is `effectiveAction` or `effectiveAnomaly`.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Pairing Pairing.Operator TensorProduct Koszul
open Pairing.Operator.PairingData Pairing.Defect Pairing.Defect.Intrinsic
open Pairing.Defect.Intrinsic.Wall
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t : ℕ} {P : Parameters R} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

namespace Pairing.Defect.Intrinsic.Wall

/-! ### Definitions -/

/-- Chosen words which present a small coupling. -/
def chosenFamily {ν : Type} {H T d : ℕ} {F : PairingData ν H T} (g : F.SpaceAt P d) :
    Family ν H R := .ofPresentation (Classical.choice (presentation_exists F P d g))

theorem chosenFamily_value {ν : Type} {H T d : ℕ} {F : PairingData ν H T} (g : F.SpaceAt P d) :
    (chosenFamily g).value F = g.val := (Classical.choice (presentation_exists F P d g)).presents

/-- Presentations of the couplings give families of words for a wall. -/
theorem wallFamilies {g₀ g₁ : G.SpaceAt P (h+0+(t+1))} {δ : Local G.odd A 0 ⊗[ℂ] R}
    (B₀ : Presentation G P (h+0+(t+1)) g₀) (B₁ : Presentation G P (h+0+(t+1)) g₁)
    {y : Family (Label ι κ 0) h R} (hy : Presents G A P y δ) :
    WallFamilies G A P (.ofPresentation B₀) (.ofPresentation B₁) y :=
  ⟨Family.homogeneous_presentation B₀, Family.homogeneous_presentation B₁,
    Family.small_presentation B₀, Family.small_presentation B₁, hy.homogeneous, hy.small⟩

variable (g₀ g₁ : G.SpaceAt P (h+0+(t+1))) (δ : FiniteCoupling G A P)

theorem chosenFamilies : WallFamilies G A P (chosenFamily g₀) (chosenFamily g₁) δ.prop.choose :=
  wallFamilies _ _ δ.prop.choose_spec

variable (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J)

/-- **The effective action for a wall** with the bulk coupling `g₀` below it, the bulk coupling `g₁`
above it and the coupling `δ` on it: the sum over connected graphs for chosen words which present
the couplings. -/
def effectiveAction (L : ℝ) : Response σ R :=
  action φ ψ P.hbar ((chosenFamily g₀).add (chosenFamily g₁)) (sides _ _) δ.prop.choose
    (Finite.vertexBound P ((chosenFamily g₀).add (chosenFamily g₁))) L

/-- **The anomaly of the effective action for a wall**, that is, the left side of the master
equation. -/
def effectiveAnomaly (L : ℝ) : Response σ R :=
  anomaly φ ψ P.hbar ((chosenFamily g₀).add (chosenFamily g₁)) (sides _ _) δ.prop.choose
    (Finite.vertexBound P ((chosenFamily g₀).add (chosenFamily g₁))) L

/-- **The couplings of the theory with the additional letters** for chosen words: the bulk coupling
is `g₀ - e g₀ + e g₁`. -/
def stepCoupling : StepCoupling G A P := (chosenFamilies g₀ g₁ δ).stepCoupling

end Pairing.Defect.Intrinsic.Wall

/-- The effective action for a wall or its anomaly. -/
def Quantity.effective (q : Quantity) (g₀ g₁ : G.SpaceAt P (h+0+(t+1))) (δ : FiniteCoupling G A P)
    (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (L : ℝ) : Response σ R :=
  match q with
  | value => effectiveAction g₀ g₁ δ φ ψ L
  | anomaly => effectiveAnomaly g₀ g₁ δ φ ψ L

/-! ### Other words for the couplings -/

section

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
  {g₀ g₁ : G.SpaceAt P (h+0+(t+1))} {δ : FiniteCoupling G A P}
  (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) {N : ℕ} {L : ℝ}

include hG hA hd

/-- The action and the anomaly can be computed from all families of words which present the
couplings. -/
theorem Quantity.effective_eq (q : Quantity) {b₀ b₁ : Family ι (h+0) R}
    {y : Family (Label ι κ 0) h R} (hb : WallFamilies G A P b₀ b₁ y) (v₀ : b₀.value G = g₀.val)
    (v₁ : b₁.value G = g₁.val) (v : y.value (theory G.odd A 0) = δ.val)
    (hN : Finite.vertexBound P (b₀.add b₁) ≤ N) (hL : 0 < L) :
    q.effective g₀ g₁ δ φ ψ L = q.wall φ ψ P.hbar (b₀.add b₁) (sides b₀ b₁) y N L := by
  refine Eq.trans ?_ (q.wall_independent hG hA hd φ ψ hL (chosenFamilies g₀ g₁ δ) hb
    ((chosenFamily_value g₀).trans v₀.symm) ((chosenFamily_value g₁).trans v₁.symm)
      (δ.prop.choose_spec.value_eq.trans v.symm) le_rfl hN)
  cases q <;> rfl

section Presentations

variable (B₀ : Presentation G P (h+0+(t+1)) g₀) (B₁ : Presentation G P (h+0+(t+1)) g₁)
  {y : Family (Label ι κ 0) h R} (hy : Presents G A P y δ.val)
  (hN : Finite.vertexBound P ((Family.ofPresentation B₀).add (.ofPresentation B₁)) ≤ N)
  (hL : 0 < L)

include hy hN hL

/-- **The action can be computed from any presentations of the couplings.** -/
theorem Pairing.Defect.Intrinsic.Wall.action_eq : effectiveAction g₀ g₁ δ φ ψ L =
    action φ ψ P.hbar ((Family.ofPresentation B₀).add (.ofPresentation B₁)) (sides _ _) y N L :=
  Quantity.value.effective_eq hG hA hd φ ψ (wallFamilies B₀ B₁ hy) B₀.presents B₁.presents
    hy.value_eq hN hL

/-- **The anomaly can be computed from any presentations of the couplings.** -/
theorem Pairing.Defect.Intrinsic.Wall.anomaly_eq : effectiveAnomaly g₀ g₁ δ φ ψ L =
    anomaly φ ψ P.hbar ((Family.ofPresentation B₀).add (.ofPresentation B₁)) (sides _ _) y N L :=
  Quantity.anomaly.effective_eq hG hA hd φ ψ (wallFamilies B₀ B₁ hy) B₀.presents B₁.presents
    hy.value_eq hN hL

end Presentations

/-! ### The same bulk coupling on the two sides -/

/-- For the same bulk coupling on the two sides the sums are those of statement D12. -/
theorem Quantity.effective_same (q : Quantity) (g : G.SpaceAt P (h+0+(t+1)))
    (δ : FiniteCoupling G A P) (hL : 0 < L) :
    q.effective g g δ φ ψ L = q.coupling φ ψ g δ L := by
  have hb := chosenFamilies g g δ
  let M := max (Finite.vertexBound P ((chosenFamily g).add (chosenFamily g)))
    (Finite.vertexBound P (chosenFamily g))
  have h1 {K : Type} [Fintype K] : IsSplitting (Sum.elim id id : K ⊕ K → K) (fun _ => 1)
      (Sum.elim (fun _ r => if r = false then 1 else 0) fun _ r => if r = true then 1 else 0)
      fun _ _ => 1 := by
    intro a r
    rw [Fintype.sum_sum_type]
    cases r <;> simp
  rw [q.effective_eq hG hA hd φ ψ hb (chosenFamily_value g) (chosenFamily_value g)
      δ.prop.choose_spec.value_eq (le_max_left _ _ : _ ≤ M) hL,
    q.coupling_eq φ ψ hG hA hd one_pos hb.homogeneous₀ hb.small₀ (chosenFamily_value g)
      δ.prop.choose_spec (le_max_right _ _ : _ ≤ M) hL, ← q.wall_one φ ψ P.hbar hL]
  refine q.wall_copy φ ψ P.hbar hL (b := chosenFamily g)
    (b' := (chosenFamily g).add (chosenFamily g)) ⟨?_, ?_, ?_⟩ h1 _ M
  iterate 2 rintro (k | k) <;> rfl
  rintro (k | k) <;> exact (one_smul ℂ _).symm

/-- **For the same bulk coupling on the two sides** the action is the one of statement D12. -/
theorem Pairing.Defect.Intrinsic.Wall.action_same (g : G.SpaceAt P (h+0+(t+1)))
    (δ : FiniteCoupling G A P) (hL : 0 < L) :
    effectiveAction g g δ φ ψ L = FiniteCoupling.action φ ψ g δ L :=
  Quantity.value.effective_same hG hA hd φ ψ g δ hL

/-- For the same bulk coupling on the two sides the anomaly is the one of statement D12. -/
theorem Pairing.Defect.Intrinsic.Wall.anomaly_same (g : G.SpaceAt P (h+0+(t+1)))
    (δ : FiniteCoupling G A P) (hL : 0 < L) :
    effectiveAnomaly g g δ φ ψ L = FiniteCoupling.anomaly φ ψ g δ L :=
  Quantity.anomaly.effective_same hG hA hd φ ψ g δ hL

/-! ### Couplings with letters `e` -/

/-- **The sums for couplings with letters `e`** are the action and the anomaly for their values at
`e = m - j/2` below the wall, at `e = m + j/2` above the wall, and at `e = m` on the wall. Here `m`
is the mean value of `e` and `j` its jump at the wall. -/
theorem Quantity.effective_jump (q : Quantity) (X : StepCoupling G A P) (m j : ℂ)
    (hN : Finite.vertexBound P X.bulkWords.core ≤ N) (hL : 0 < L) :
    q.wall φ ψ P.hbar X.bulkWords.core (X.bulkWords.step m j) (X.wallWords.coreAt m) N L =
      q.effective (X.bulkAt (m - j/2)) (X.bulkAt (m + j/2)) (X.wallAt m) φ ψ L := by
  have h1 : WallFamilies G A P (X.bulkWords.coreAt (m - j/2)) (X.bulkWords.coreAt (m + j/2))
      (X.wallWords.coreAt m) :=
    ⟨(bulkLabels G).homogeneous_coreAt X.bulk_homogeneous _,
      (bulkLabels G).homogeneous_coreAt X.bulk_homogeneous _,
      StepLabels.small_coreAt X.bulk_small _, StepLabels.small_coreAt X.bulk_small _,
      (X.presents_coreAt m).homogeneous, (X.presents_coreAt m).small⟩
  let M := max N (Finite.vertexBound P
    ((X.bulkWords.coreAt (m - j/2)).add (X.bulkWords.coreAt (m + j/2))))
  rw [← q.wall_stable φ ψ P.hbar hL _ X.bulk_small h1.small hN (le_max_left N _ : N ≤ M),
    q.wall_jump φ ψ P.hbar _ M hL,
    q.effective_eq hG hA hd φ ψ h1 rfl rfl rfl (le_max_right N _) hL]

/-- The sums for couplings with letters `e`, if `e` is zero below the wall and one above it. -/
theorem Quantity.effective_step (q : Quantity) (X : StepCoupling G A P)
    (hN : Finite.vertexBound P X.bulkWords.core ≤ N) (hL : 0 < L) :
    q.wall φ ψ P.hbar X.bulkWords.core (X.bulkWords.step (1/2) 1) (X.wallWords.coreAt (1/2)) N L =
      q.effective (X.bulkAt 0) (X.bulkAt 1) (X.wallAt (1/2)) φ ψ L := by
  have h1 := q.effective_jump hG hA hd φ ψ X (1/2) 1 hN hL
  rwa [sub_self, add_halves] at h1

end

/-! ### The values of the couplings which are given by families for a wall -/

namespace Pairing.Defect.Intrinsic.Wall

variable {g₀ g₁ : G.SpaceAt P (h+0+(t+1))} {δ : FiniteCoupling G A P}

/-- A coupling on the wall which is given by words without letters `e` does not depend on the value
of `e`. -/
theorem plainWall_wallAt {b : StepFamily ι (h+0) R} {y : Family (Label ι κ 0) h R}
    (h1 : (bulkLift b).Homogeneous G.withStep P (h+0+(t+1))) (h2 : (bulkLift b).Small P)
    (hy : Presents G A P y δ.val) (z : ℂ) :
    (plainWall h1 h2 hy.homogeneous hy.small).wallAt z = δ :=
  Subtype.ext ((congrArg (Family.value _) (StepFamily.plain_coreAt y z)).trans hy.value_eq)

section Families

variable {b₀ b₁ : Family ι (h+0) R} {y : Family (Label ι κ 0) h R}
  (hb : WallFamilies G A P b₀ b₁ y)

theorem WallFamilies.bulk_value (z : ℂ) : (hb.stepCoupling.bulkAt z).val =
    b₀.value G + (-z • b₀.value G + z • b₁.value G) := steps_coreAt_value b₀ b₁ z

/-- The value for `e = 0` is the coupling below the wall. -/
theorem WallFamilies.below (v : b₀.value G = g₀.val) : hb.stepCoupling.bulkAt 0 = g₀ :=
  Subtype.ext ((hb.bulk_value 0).trans (by rw [v]; module))

/-- The value for `e = 1` is the coupling above the wall. -/
theorem WallFamilies.above (v : b₁.value G = g₁.val) : hb.stepCoupling.bulkAt 1 = g₁ :=
  Subtype.ext ((hb.bulk_value 1).trans (by rw [v]; module))

/-- The value on the wall does not depend on `e`. -/
theorem WallFamilies.onWall (v : y.value (theory G.odd A 0) = δ.val) (z : ℂ) :
    hb.stepCoupling.wallAt z = δ :=
  plainWall_wallAt _ _ ⟨hb.homogeneous, hb.small, v⟩ z

end Families

variable (g₀ g₁ δ)

theorem stepCoupling_below : (stepCoupling g₀ g₁ δ).bulkAt 0 = g₀ :=
  (chosenFamilies g₀ g₁ δ).below (chosenFamily_value g₀)

theorem stepCoupling_above : (stepCoupling g₀ g₁ δ).bulkAt 1 = g₁ :=
  (chosenFamilies g₀ g₁ δ).above (chosenFamily_value g₁)

theorem stepCoupling_wall (z : ℂ) : (stepCoupling g₀ g₁ δ).wallAt z = δ :=
  (chosenFamilies g₀ g₁ δ).onWall δ.prop.choose_spec.value_eq z

end Pairing.Defect.Intrinsic.Wall
end HTProof
end
