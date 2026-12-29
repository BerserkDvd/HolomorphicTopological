module

public import HTProof.Fields.FiniteCouplingValues
public import HTProof.Fields.Wall.StepFamilies
public import HTProof.Fields.Wall.StepVectorField

/-!
# Couplings of the theory with the additional letters

Layer F, for statement D13 of `SPEC.md`. In the theory with the additional letters `e` and `f`
consider couplings which contain `f` only in the source `(-1)^(h+t) j f` on the wall. They are given
by words with letters `e` in front of words of the given theory, and by words with only letters `e`,
in the bulk and on the wall (`StepCoupling`, with the two couplings `StepCoupling.bulk` and
`StepCoupling.wall`). For `e = z`, `∂e = 0` and `f = 0` only the words of the first kind contribute,
and the values are couplings `StepCoupling.bulkAt z` and `StepCoupling.wallAt z` of the given theory
(`StepCoupling.evaluate_bulk`, `StepCoupling.evaluate_wall`).

Shift the two couplings by a new odd parameter `θ` times the vector field of the theory with the
additional letters. The shifted couplings are again of this kind (`StepCoupling.exists_shifted`),
because the vector field does not contain `f`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct Koszul JetWord OddExtension
open Quantum (Change inclusion)
open scoped Classical

variable {ι κ R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] {h t : ℕ}
  {P : Parameters R} {Q : Parameters V} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

/-- **Couplings of the theory with the additional letters** which contain the letter `f` only in the
source on the wall. The bulk coupling is given by the words `bulkWords` of the given theory with
letters `e` in front of them and by the words `bulkPure` with only letters `e`, all with small
coefficients. The coupling on the wall is given by `wallWords`, `wallPure` and the source. The words
in `wallWords` can have arbitrary coefficients if they have only letters of the bulk. -/
structure StepCoupling (G : PairingData ι (h+0) (t+1)) (A : PairingData κ h t)
    (P : Parameters R) where
  bulkWords : StepFamily ι (h+0) R
  bulkPure : Family (ι ⊕ Bool) (h+0) R
  wallWords : StepFamily (Label ι κ 0) h R
  wallPure : Family (Label (ι ⊕ Bool) κ 0) h R
  bulk_homogeneous : (bulkLift bulkWords).Homogeneous G.withStep P (h+0+(t+1))
  bulk_small : (bulkLift bulkWords).Small P
  bulkPure_homogeneous : bulkPure.Homogeneous G.withStep P (h+0+(t+1))
  bulkPure_small : bulkPure.Small P
  bulkPure_letter : ∀ k l, (bulkPure.word k).label l = .inr false
  wall_homogeneous : (wallLift wallWords).Homogeneous (theory G.withStep.odd A 0) P (h+t)
  wall_small : SmallOnDefect P (wallLift wallWords)
  wallPure_homogeneous : wallPure.Homogeneous (theory G.withStep.odd A 0) P (h+t)
  wallPure_small : wallPure.Small P
  wallPure_letter : ∀ k l, (wallPure.word k).label l = .inl (.inr false, 0)

namespace StepCoupling

variable (X : StepCoupling G A P)

/-! ### The families and the couplings -/

/-- All words of the bulk coupling. -/
def bulkFamily : Family (ι ⊕ Bool) (h+0) R := (bulkLift X.bulkWords).add X.bulkPure

/-- All words of the coupling on the wall except the words with only letters `e`. -/
def wallCoreFamily (j : ℂ) : Family (Label (ι ⊕ Bool) κ 0) h R :=
  (wallLift X.wallWords).add (source ι κ R h t j)

/-- All words of the coupling on the wall. -/
def wallFamily (j : ℂ) : Family (Label (ι ⊕ Bool) κ 0) h R := (X.wallCoreFamily j).add X.wallPure

theorem bulkFamily_homogeneous : X.bulkFamily.Homogeneous G.withStep P (h+0+(t+1)) :=
  X.bulk_homogeneous.add X.bulkPure_homogeneous

theorem bulkFamily_small : X.bulkFamily.Small P :=
  Sum.forall.mpr ⟨X.bulk_small, X.bulkPure_small⟩

/-- **The bulk coupling** of the theory with the additional letters. -/
def bulk : G.withStep.SpaceAt P (h+0+(t+1)) := ⟨X.bulkFamily.value G.withStep,
  Family.value_mem X.bulkFamily_homogeneous X.bulkFamily_small⟩

theorem wallCore_presents (j : ℂ) : Presents G.withStep A P (X.wallCoreFamily j)
    ((X.wallCoreFamily j).value (theory G.withStep.odd A 0)) :=
  ⟨X.wall_homogeneous.add (source_homogeneous j), X.wall_small.add_source j, rfl⟩

theorem wall_presents (j : ℂ) : Presents G.withStep A P (X.wallFamily j)
    ((X.wallFamily j).value (theory G.withStep.odd A 0)) :=
  ⟨(X.wallCore_presents j).homogeneous.add X.wallPure_homogeneous,
    Sum.forall.mpr ⟨(X.wallCore_presents j).small, fun k => .inl (X.wallPure_small k)⟩, rfl⟩

/-- **The coupling on the wall** of the theory with the additional letters, with the source of the
jump `j`. -/
def wall (j : ℂ) : FiniteCoupling G.withStep A P := ⟨_, _, X.wall_presents j⟩

/-- If the words with only letters `e` in the bulk add up to zero, the bulk coupling is given by the
other words. -/
theorem bulk_value (h0 : X.bulkPure.value G.withStep = 0) :
    (bulkLift X.bulkWords).value G.withStep = X.bulk.val :=
  (add_zero _).symm.trans ((congrArg (_ + ·) h0.symm).trans (Family.value_add _ _).symm)

/-- The same for the coupling on the wall. -/
theorem wallCore_presents_wall (h0 : X.wallPure.value (theory G.withStep.odd A 0) = 0) (j : ℂ) :
    Presents G.withStep A P (X.wallCoreFamily j) (X.wall j).val :=
  ⟨(X.wallCore_presents j).homogeneous, (X.wallCore_presents j).small,
    (add_zero _).symm.trans ((congrArg (_ + ·) h0.symm).trans (Family.value_add _ _).symm)⟩

/-- The words of the bulk coupling do not contain the letter `f`. -/
theorem bulk_partnerFree (k : X.bulkFamily.Index) :
    X.bulkFamily.word k ∈ StepLabels.partnerFree id (h+0) := by
  rcases k with k | k
  · exact (bulkLabels G).toWord_partnerFree _
  · exact fun l hl => Bool.false_ne_true (Sum.inr.inj ((X.bulkPure_letter k l).symm.trans hl))

/-- The words of the coupling on the wall except the source do not contain the letter `f`. -/
theorem wall_partnerFree (j : ℂ) (k : (X.wallFamily j).Index) :
    (X.wallFamily j).word k ∈ StepLabels.partnerFree wallKind h ∨
      IsSource ((X.wallFamily j).word k) := by
  rcases k with (k | k) | k
  · exact .inl ((wallLabels G A).toWord_partnerFree _)
  · exact .inr ⟨rfl, source_isLeft j k⟩
  · exact .inl fun l hl => Bool.false_ne_true (Sum.inr.inj
      ((congrArg wallKind (X.wallPure_letter k l)).symm.trans hl))

/-! ### The values for constant `e` -/

/-- The words on the wall for `e = z` present a coupling on the wall. -/
theorem presents_coreAt (z : ℂ) : Presents G A P (X.wallWords.coreAt z)
    ((X.wallWords.coreAt z).value (theory G.odd A 0)) :=
  ⟨(wallLabels G A).homogeneous_coreAt X.wall_homogeneous z,
    fun k => (smallOnDefect_lift.mp X.wall_small k).imp_left
      ((P.ideal.restrictScalars ℂ).smul_mem _), rfl⟩

/-- **The bulk coupling for `e = z`**: a coupling of the given theory. -/
def bulkAt (z : ℂ) : G.SpaceAt P (h+0+(t+1)) := ⟨(X.bulkWords.coreAt z).value G,
  Family.value_mem ((bulkLabels G).homogeneous_coreAt X.bulk_homogeneous z)
    (StepLabels.small_coreAt X.bulk_small z)⟩

/-- **The coupling on the wall for `e = z`**: a coupling of the given theory. -/
def wallAt (z : ℂ) : FiniteCoupling G A P := ⟨_, _, X.presents_coreAt z⟩

theorem evaluate_bulk (z : ℂ) :
    ((bulkLabels G).evaluate z).rTensor R X.bulk.val = (X.bulkAt z).val :=
  (congrArg _ (Family.value_add _ _)).trans
    ((bulkLabels G).evaluate_presented z X.bulkWords X.bulkPure_letter)

theorem evaluate_wall (j z : ℂ) :
    ((wallLabels G A).evaluate z).rTensor R (X.wall j).val = (X.wallAt z).val := by
  have h1 : ((wallLabels G A).evaluate z).rTensor R
      ((source ι κ R h t j).value (theory G.withStep.odd A 0)) = 0 := by
    rw [(wallLabels G A).evaluate_value]
    exact Finset.sum_eq_zero fun k _ => (congrArg (· ⊗ₜ[ℂ] _)
      ((wallLabels G A).evaluate_partner z (j := (0 : Fin 1)) rfl)).trans (zero_tmul _ _)
  change ((wallLabels G A).evaluate z).rTensor R ((X.wallFamily j).value _) = _
  rw [wallFamily, Family.value_add, wallCoreFamily, Family.value_add, add_right_comm, map_add, h1]
  exact (add_zero _).trans ((wallLabels G A).evaluate_presented z X.wallWords X.wallPure_letter)

/-! ### Change of the parameters -/

section Map

variable (f : Change P Q)

/-- The couplings with the images of the coefficients under a morphism of the parameters. -/
def map : StepCoupling G A Q where
  bulkWords := X.bulkWords.map f.alg
  bulkPure := X.bulkPure.map f.alg
  wallWords := X.wallWords.map f.alg
  wallPure := X.wallPure.map f.alg
  bulk_homogeneous := X.bulk_homogeneous.map f
  bulk_small k := f.ideal _ (X.bulk_small k)
  bulkPure_homogeneous := X.bulkPure_homogeneous.map f
  bulkPure_small k := f.ideal _ (X.bulkPure_small k)
  bulkPure_letter := X.bulkPure_letter
  wall_homogeneous := X.wall_homogeneous.map f
  wall_small := X.wall_small.map f
  wallPure_homogeneous := X.wallPure_homogeneous.map f
  wallPure_small k := f.ideal _ (X.wallPure_small k)
  wallPure_letter := X.wallPure_letter

theorem map_bulk : (X.map f).bulk = Quantum.transport G.withStep f X.bulk :=
  Subtype.ext ((Finset.sum_congr rfl fun k _ => by rcases k with k | k <;> rfl).trans
    (X.bulkFamily.value_map f.alg.toLinearMap))

theorem map_wall (j : ℂ) : (X.map f).wall j = (X.wall j).transport f := by
  refine Subtype.ext ((Finset.sum_congr rfl fun k _ => ?_).trans
    ((X.wallFamily j).value_map f.alg.toLinearMap))
  rcases k with (k | k) | k
  · rfl
  · refine congrArg (_ ⊗ₜ[ℂ] ·) (Eq.symm ?_)
    change f.alg ((leafSign h t * j) • 1) = _
    rw [map_smul, map_one]
    rfl
  · rfl

theorem map_bulkAt (z : ℂ) : (X.map f).bulkAt z = Quantum.transport G f (X.bulkAt z) := by
  refine Subtype.ext (Eq.trans ?_ ((X.bulkWords.coreAt z).value_map f.alg.toLinearMap))
  exact Finset.sum_congr rfl fun k _ => congrArg (_ ⊗ₜ[ℂ] ·) (map_smul f.alg _ _).symm

theorem map_wallAt (z : ℂ) : (X.map f).wallAt z = (X.wallAt z).transport f := by
  refine Subtype.ext (Eq.trans ?_ ((X.wallWords.coreAt z).value_map f.alg.toLinearMap))
  exact Finset.sum_congr rfl fun k _ => congrArg (_ ⊗ₜ[ℂ] ·) (map_smul f.alg _ _).symm

end Map

/-! ### The couplings shifted along the vector field -/

section Shifted

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (j : ℂ)

/-- The first component of the vector field of the theory with the additional letters. -/
def bulkEta : G.withStep.SpaceAt P (h+0+(t+1)+1) :=
  Intrinsic.bulkEta (PairingData.withStep_compatible hG) (dim_pos one_pos) X.bulk

/-- The second component of the vector field of the theory with the additional letters. -/
def wallEta : (theory G.withStep.odd A 0).SpaceAt P (h+t+1) :=
  FiniteCoupling.eta hd one_pos X.bulk (X.wall j)

include hA in
/-- **The shifted couplings** of the theory with the additional letters are again couplings which
contain the letter `f` only in the source. -/
theorem exists_shifted : ∃ Y : StepCoupling G A P.extend,
    Y.bulk = G.withStep.shiftCoupling P X.bulk (X.bulkEta hG) ∧
      Y.wall j = (X.wall j).shift (X.wallEta hd j) := by
  -- the bulk coupling
  have p1 : (G.withStep.shiftCoupling P X.bulk (X.bulkEta hG)).val ∈
      smallSpan G.withStep P.extend (StepLabels.partnerFree id (h+0)) :=
    add_mem (smallSpan_base (value_mem_smallSpan X.bulk_partnerFree X.bulkFamily_small))
      (smallSpan_theta (eta_partnerFree (PairingData.withStep_compatible hG) (dim_pos one_pos) _
        X.bulkFamily_homogeneous X.bulkFamily_small rfl X.bulk_partnerFree))
  obtain ⟨b, u, h1, h2, h3, h4, h5, h6⟩ := (bulkLabels G).exists_stepFamily P.extend
    (G.withStep.shiftCoupling P X.bulk (X.bulkEta hG)).prop p1
  -- the multiple of the vector field on the wall
  let F := theory G.withStep.odd A 0
  have p2 : (X.wallEta hd j).val ∈ smallSpan F P (StepLabels.partnerFree wallKind h) := by
    rw [wallEta, FiniteCoupling.eta_eq hA hd one_pos (Family.presentation (g := X.bulk)
      X.bulkFamily_homogeneous X.bulkFamily_small rfl) (X.wall_presents j) le_rfl]
    exact Finite.eta_partnerFree X.bulkFamily_small (X.wall_presents j).small X.bulk_partnerFree
      (X.wall_partnerFree j) hd one_pos _
  have p3 : F.moveTheta P (X.wallEta hd j).val ∈
      couplings P.extend.parity F.odd h P.extend.ideal (h+t) := by
    have h7 := (F.shiftCoupling P 0 (X.wallEta hd j)).prop
    change (base P.parity).toLinearMap.lTensor _ 0 + _ ∈ _ at h7
    rwa [map_zero, zero_add] at h7
  obtain ⟨y, u', h1', h2', h3', h4', h5', h6'⟩ := (wallLabels G A).exists_stepFamily P.extend p3
    (smallSpan_theta p2)
  let X' := X.map (inclusion P)
  refine ⟨⟨b, u, X'.wallWords.add y, X'.wallPure.add u', h1, h2, h3, h4, h5,
    Sum.forall.mpr ⟨X'.wall_homogeneous, h1'⟩,
    Sum.forall.mpr ⟨X'.wall_small, fun k => .inl (h2' k)⟩, X'.wallPure_homogeneous.add h3',
    Sum.forall.mpr ⟨X'.wallPure_small, h4'⟩, Sum.forall.mpr ⟨X'.wallPure_letter, h5'⟩⟩,
    Subtype.ext ((Family.value_add _ _).trans h6), Subtype.ext ?_⟩
  have h7 : (X'.wallFamily j).value F = _ := congrArg Subtype.val (X.map_wall (inclusion P) j)
  refine Eq.trans ?_ (congrArg₂ (· + ·) h7 h6')
  change (((wallLift (X'.wallWords.add y)).add _).add (X'.wallPure.add u')).value F = _
  simp only [wallFamily, wallCoreFamily, Family.value_add, StepFamily.value_lift_add]
  abel

end Shifted

end StepCoupling

end HTProof.Pairing.Defect.Intrinsic.Wall
end
