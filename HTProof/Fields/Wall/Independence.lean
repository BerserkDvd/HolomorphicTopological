module

public import HTProof.Fields.Wall.SmallScales
public import HTProof.Fields.Wall.StepRepresentatives
public import HTProof.Fields.Wall.Variation

/-!
# The sums for a wall depend only on the couplings

Layer D, for statement D13 of `SPEC.md`. Let words present small bulk couplings `g₀` below and `g₁`
above the wall and a coupling on the wall (`WallFamilies`). The action and the anomaly for the wall,
with sufficiently many vertices, do not depend on the words (`Quantity.wall_independent`).

For the proof the two bulk couplings are combined in the coupling `g₀ - e g₀ + e g₁` of the theory
with the additional letter `e`, which is zero below the wall and one above it. The sums for the
family `steps` of words for this coupling are those for the two families of bulk words
(`Quantity.wall_steps`). By `Quantity.limit` they are limits of the sums of statement D12, which
depend only on the couplings. Other words for `g₀` and `g₁` change the coupling by words with a
derivative of `e`, and these do not contribute to the sums for the wall (`Quantity.wall_drop`).

Conversely let the letter `e` have the mean value `m` and the jump `j` at the wall. Then the sums
for every family of words with letters `e` are the sums for its values at `e = m - j/2`, below the
wall, and at `e = m + j/2`, above the wall (`Quantity.wall_jump`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Pairing Pairing.Operator TensorProduct Koszul JetWord Filter Topology
open Pairing.Operator.PairingData Pairing.Defect Pairing.Defect.Intrinsic
open Pairing.Defect.Intrinsic.Wall
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t : ℕ} {P : Parameters R} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

/-! ### Words with letters `e` and the two sides of the wall -/

omit [Ring R] [Algebra ℂ R] in
/-- For the mean value `1/2` and the jump `1` the letter `e` is zero below the wall and one above
it. -/
theorem Pairing.StepFamily.step_half (b : StepFamily ι (h+0) R) (k : b.Index) (r : Bool) :
    b.step (1/2) 1 k r = (b.word k).value (if r = true then 1 else 0) := by
  change (b.word k).value (if r = true then 1/2 + 1/2 else 1/2 - 1/2) = _
  norm_num

/-- The step functions of the words `1`, `-e` and `e` add up to those of the two sides. -/
theorem Pairing.Defect.Intrinsic.Wall.sides_splitting {K₀ K₁ : Type} [Fintype K₀] [Fintype K₁] :
    IsSplitting (Sum.elim .inl (Sum.elim .inl .inr) : K₀ ⊕ (K₀ ⊕ K₁) → K₀ ⊕ K₁) (fun _ => 1)
      (Sum.elim (fun _ _ => 1) (Sum.elim (fun _ r => -if r = true then 1 else 0)
        fun _ r => if r = true then 1 else 0))
      (Sum.elim (fun _ r => if r = false then 1 else 0) fun _ r => if r = true then 1 else 0) := by
  rintro (a | a) r <;> cases r <;> simp [Fintype.sum_sum_type]

namespace Quantity

variable (q : Quantity) (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) (ℏ : R)
  (y : Family (Label ι κ 0) h R) (N : ℕ) {L : ℝ} (hL : 0 < L)

include hL

/-- **The sums for two bulk families**, below and above the wall, are the sums for the family with
the letter `e`. -/
theorem wall_steps (b₀ b₁ : Family ι (h+0) R) :
    q.wall φ ψ ℏ (steps b₀ b₁).core ((steps b₀ b₁).step (1/2) 1) y N L =
      q.wall φ ψ ℏ (b₀.add b₁) (sides b₀ b₁) y N L := by
  have h1 : (steps b₀ b₁).step (1/2) 1 = (Sum.elim (fun _ _ => 1)
      (Sum.elim (fun _ r => -if r = true then 1 else 0) fun _ r => if r = true then 1 else 0) :
        b₀.Index ⊕ (b₀.Index ⊕ b₁.Index) → Bool → ℂ) := by
    funext k r
    refine (StepFamily.step_half _ _ _).trans ?_
    rcases k with k | k | k
    · exact StepFamily.value_plain b₀ _ k
    · exact (oneLetter_value _ _ _).trans (by rw [MvPolynomial.constantCoeff_C, neg_one_mul]; rfl)
    · exact (oneLetter_value _ _ _).trans (by rw [MvPolynomial.constantCoeff_C, one_mul]; rfl)
  rw [h1]
  refine q.wall_copy φ ψ ℏ hL (b' := (steps b₀ b₁).core) (b := b₀.add b₁) ⟨?_, ?_, ?_⟩
    sides_splitting y N
  iterate 2 rintro (k | k | k) <;> rfl
  rintro (k | k | k) <;> exact (one_smul ℂ _).symm

/-- **The sums for a family of words with letters `e`** are the sums for its values at
`e = m - j/2`, below the wall, and at `e = m + j/2`, above the wall. -/
theorem wall_jump (b : StepFamily ι (h+0) R) (m j : ℂ) :
    q.wall φ ψ ℏ b.core (b.step m j) y N L =
      q.wall φ ψ ℏ ((b.coreAt (m - j/2)).add (b.coreAt (m + j/2)))
        (sides (b.coreAt (m - j/2)) (b.coreAt (m + j/2))) y N L := by
  have h1 : IsSplitting (Sum.elim id id : b.Index ⊕ b.Index → b.Index)
      (Sum.elim (fun k => (b.word k).value (m - j/2)) fun k => (b.word k).value (m + j/2))
      (Sum.elim (fun _ r => if r = false then 1 else 0) fun _ r => if r = true then 1 else 0)
      (b.step m j) := by
    intro a r
    rw [Fintype.sum_sum_type]
    cases r <;> simp [StepFamily.step, StepWord.step]
  refine (q.wall_copy φ ψ ℏ hL (b := b.core)
    (b' := (b.coreAt (m - j/2)).add (b.coreAt (m + j/2))) ⟨?_, ?_, ?_⟩ h1 y N).symm
  iterate 3 rintro (k | k) <;> rfl

/-- Words whose value is zero can be omitted. -/
theorem wall_drop (b : StepFamily ι (h+0) R) {D : StepFamily ι (h+0) R}
    (hD : ∀ k z, (D.word k).value z = 0) :
    q.wall φ ψ ℏ (b.add D).core ((b.add D).step (1/2) 1) y N L =
      q.wall φ ψ ℏ b.core (b.step (1/2) 1) y N L := by
  have h1 : IsSplitting (Sum.inl : b.Index → b.Index ⊕ D.Index) (fun _ => 1) (b.step (1/2) 1)
      ((b.add D).step (1/2) 1) := by
    rintro (a | a) r
    · refine Eq.trans ?_ (Fintype.sum_eq_single a fun k hk => ite_eq_right fun h =>
        hk (Sum.inl.inj h)).symm
      rw [ite_eq_left rfl, one_mul]
      rfl
    · exact (hD a _).trans (Finset.sum_eq_zero fun k _ => ite_eq_right Sum.inl_ne_inr).symm
  exact (q.wall_copy φ ψ ℏ hL (b := (b.add D).core) (b' := b.core)
    ⟨fun _ => rfl, fun _ => rfl, fun _ => (one_smul ℂ _).symm⟩ h1 y N).symm

end Quantity

/-! ### Families of words for a wall -/

namespace Pairing.Defect.Intrinsic.Wall

/-- The family without words. -/
def noWords {ν : Type} {H : ℕ} : Family ν H R :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim⟩

theorem noWords_value {ν : Type} {H T : ℕ} (F : PairingData ν H T) :
    (noWords : Family ν H R).value F = 0 := by
  unfold Family.value PairingData.present
  exact Finset.sum_eq_zero fun k _ => Empty.elim k

/-- **Families of words which present couplings for a wall**: small bulk couplings below and above
the wall, and a coupling on the wall. -/
structure WallFamilies (G : PairingData ι (h+0) (t+1)) (A : PairingData κ h t) (P : Parameters R)
    (b₀ b₁ : Family ι (h+0) R) (y : Family (Label ι κ 0) h R) : Prop where
  homogeneous₀ : b₀.Homogeneous G P (h+0+(t+1))
  homogeneous₁ : b₁.Homogeneous G P (h+0+(t+1))
  small₀ : b₀.Small P
  small₁ : b₁.Small P
  homogeneous : y.Homogeneous (theory G.odd A 0) P (h+t)
  small : SmallOnDefect P y

/-- **Couplings of the theory with the additional letters without letters `e` on the wall.** The
bulk coupling is given by words `b` with letters `e`, and the coupling on the wall by words `y` of
the given theory. -/
def plainWall {b : StepFamily ι (h+0) R} {y : Family (Label ι κ 0) h R}
    (h1 : (bulkLift b).Homogeneous G.withStep P (h+0+(t+1))) (h2 : (bulkLift b).Small P)
    (h3 : y.Homogeneous (theory G.odd A 0) P (h+t)) (h4 : SmallOnDefect P y) :
    StepCoupling G A P where
  bulkWords := b
  bulkPure := noWords
  wallWords := .plain y
  wallPure := noWords
  bulk_homogeneous := h1
  bulk_small := h2
  bulkPure_homogeneous k := k.elim
  bulkPure_small k := k.elim
  bulkPure_letter k := k.elim
  wall_homogeneous := StepFamily.plain_homogeneous (wallLabels G A) h3
  wall_small := smallOnDefect_lift.mpr h4
  wallPure_homogeneous k := k.elim
  wallPure_small k := k.elim
  wallPure_letter k := k.elim

/-- **The families as couplings of the theory with the additional letters**: the bulk coupling is
`b₀ - e b₀ + e b₁`. -/
def WallFamilies.stepCoupling {b₀ b₁ : Family ι (h+0) R} {y : Family (Label ι κ 0) h R}
    (hb : WallFamilies G A P b₀ b₁ y) : StepCoupling G A P :=
  plainWall (steps_homogeneous hb.homogeneous₀ hb.homogeneous₁) (steps_small hb.small₀ hb.small₁)
    hb.homogeneous hb.small

end Pairing.Defect.Intrinsic.Wall

/-! ### Independence of the words -/

namespace Quantity

variable (q : Quantity) (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t)
  (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) {L : ℝ} (hL : 0 < L)

include hG hA hd hL

/-- **The action and the anomaly for a wall do not depend on the words** which present the
couplings. -/
theorem wall_independent {b₀ b₁ b₀' b₁' : Family ι (h+0) R} {y y' : Family (Label ι κ 0) h R}
    (hb : WallFamilies G A P b₀ b₁ y) (hb' : WallFamilies G A P b₀' b₁' y')
    (v₀ : b₀.value G = b₀'.value G) (v₁ : b₁.value G = b₁'.value G)
    (v : y.value (theory G.odd A 0) = y'.value (theory G.odd A 0)) {N N' : ℕ}
    (hN : Finite.vertexBound P (b₀.add b₁) ≤ N) (hN' : Finite.vertexBound P (b₀'.add b₁') ≤ N') :
    q.wall φ ψ P.hbar (b₀.add b₁) (sides b₀ b₁) y N L =
      q.wall φ ψ P.hbar (b₀'.add b₁') (sides b₀' b₁') y' N' L := by
  obtain ⟨D, d1, d2, d3, d4⟩ := exists_slope hb.homogeneous₀ hb.homogeneous₁ hb.small₀ hb.small₁
    hb'.homogeneous₀ hb'.homogeneous₁ hb'.small₀ hb'.small₁ v₀ v₁
  let X := hb.stepCoupling
  let X' : StepCoupling G A P := plainWall (b := (steps b₀' b₁').add D)
    (Sum.forall.mpr ⟨hb'.stepCoupling.bulk_homogeneous, d1⟩)
    (Sum.forall.mpr ⟨hb'.stepCoupling.bulk_small, d2⟩) hb'.homogeneous hb'.small
  have e1 : X.bulk = X'.bulk := Subtype.ext ((Family.value_add _ _).trans
    ((congrArg (· + _) d4).trans (Family.value_add _ _).symm))
  have e2 : X.wall 1 = X'.wall 1 := by
    refine Subtype.ext ?_
    change (((wallLift (.plain y)).add _).add noWords).value (theory G.withStep.odd A 0) =
      (((wallLift (.plain y')).add _).add noWords).value (theory G.withStep.odd A 0)
    rw [Family.value_add, Family.value_add, Family.value_add, Family.value_add]
    exact congrArg (· + _ + _) (((wallLabels G A).plain_value y).trans ((congrArg _ v).trans
      ((wallLabels G A).plain_value y').symm))
  let M := max (max N N') (max (Finite.vertexBound P (steps b₀ b₁).core)
    (Finite.vertexBound P ((steps b₀' b₁').add D).core))
  have m1 : N ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have m2 : N' ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have m3 : Finite.vertexBound P (steps b₀ b₁).core ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have m4 : Finite.vertexBound P ((steps b₀' b₁').add D).core ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [← q.wall_stable φ ψ P.hbar hL (sides b₀ b₁) (Sum.forall.mpr ⟨hb.small₀, hb.small₁⟩) hb.small
      hN m1, ← q.wall_stable φ ψ P.hbar hL (sides b₀' b₁')
        (Sum.forall.mpr ⟨hb'.small₀, hb'.small₁⟩) hb'.small hN' m2,
    ← q.wall_steps φ ψ P.hbar y M hL, ← q.wall_steps φ ψ P.hbar y' M hL,
    ← q.wall_drop φ ψ P.hbar y' M hL _ d3]
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun p => ?_)
  rw [map_sub, sub_eq_zero]
  have l1 := q.limit φ ψ hL (1/2) 1 hG hA hd X p m3
  have l2 := q.limit φ ψ hL (1/2) 1 hG hA hd X' p m4
  rw [← e1, ← e2] at l2
  have l3 := tendsto_nhds_unique l1 l2
  change p (q.wall φ ψ P.hbar (steps b₀ b₁).core _ ((StepFamily.plain y).coreAt (1/2)) M L) =
    p (q.wall φ ψ P.hbar ((steps b₀' b₁').add D).core _ ((StepFamily.plain y').coreAt (1/2)) M L)
      at l3
  rwa [StepFamily.plain_coreAt, StepFamily.plain_coreAt] at l3

end Quantity
end HTProof
end
