module

public import HTProof.Defect
public import HTProof.Examples.SourcedLevel

/-!
# Chiral matter and a level which depends on the position

The gauge theory of `gl_n` on `ℂ^(1+r) × ℝ^s`, `r+s ≥ 1`. On the surface `ℂ` there are `N₀` `βγ`
systems and `N₁` chiral fermions in `ℂ^n`. The bulk has a Chern–Simons term `½ m tr(c ∂c)`, with the
derivative along the surface, whose coefficient is a field `e` with the source `ħ x` on the surface.
So the level is `m` times the propagator from the surface, up to a sign. It jumps for
`(r,s) = (0,1)`, it has a pole for `(1,0)`, and it is the field of a monopole for `(1,1)`.

* `level_iff`: this is a theory over every parameter algebra if and only if
  `m = (-1)^(r+s) (N₀ - N₁)`.
* `pole_iff`: the case `(r,s) = (1,0)`, on `ℂ_w × ℂ_z` with the surface `z = 0`, without matter in
  the bulk and with an additional constant level `a k`. In the graphs `e` stands for `-ħ x / z`. So
  the level is `a k - m ħ x² / z`. This is a theory if and only if `m = N₁ - N₀`, that is, if the
  level is `a k + (N₀ - N₁) ħ x² / z`.
* `fermion_master`: the master equation for one chiral fermion.

By statement D22 of `SPEC.md` the bulk of `pole_iff` without its pole is the density which one gets
from four-dimensional Chern–Simons theory, if its two topological directions are written as the
holomorphic direction `w`.
-/

@[expose] public section
noncomputable section
namespace DefectExamples

open HTProof HTProof.Pairing HTProof.Pairing.Examples Operator
open HTProof.Pairing.Defect.Intrinsic (sourced intoSourced)
open ChernSimons (matrixForm)
open ChiralDefect (flavors flavorParity)
open LevelInterface (flavors_even isLevel_matrixForm)

attribute [local instance 100] LieRing.ofAssociativeRing

section Level

variable {n α β V : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype α] [Fintype β]
  [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix n n ℂ) V] {r s : ℕ}
  (b : Module.Basis α ℂ (Matrix n n ℂ)) (e : Module.Basis β ℂ V)
  {W : Alg (cotangentOdd (1+r) (0+s) (GaugeTheory.parity α β)) (1+r)}
  (hW : W ∈ baseJets (1+r) (0+s) (GaugeTheory.parity α β))
  (hF : (ChiralSurface.bulk α β r s).Consistent (GaugeTheory.density b e W)) (hc : 0 < r+s)
  (N₀ N₁ : ℕ) (m : ℂ)

/-- The couplings of the bulk and on the surface are a solution. The density of the bulk without the
Chern–Simons term with the level `m` is `½ b[c, c] + b[c, X] + W`. -/
abbrev IsLevelSolution {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R}
    (hx : x ∈ P.ideal) (hx' : P.parity x = x) : Prop :=
  Defect.Solution (sourced Unit (ChiralSurface.bulk α β r s)) (cotangent 1 0 (flavorParity n N₀ N₁))
    one_pos hc (SourcedLevel.compatible α β r s) P
    (SourcedLevel.bulkCoupling b e hW hF (isLevel_matrixForm m 0) hx hx')
    (SourcedLevel.defectCoupling β r s b (flavors n N₀ N₁) (flavors_even N₀ N₁) hx hx'
      (k := P.hbar * x) (by rw [map_mul, P.even, hx']))

/-- **The level is fixed by the chiral matter**, in the same way in every codimension. -/
theorem level_iff : (∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R)
    (hx : x ∈ P.ideal) (hx' : P.parity x = x), IsLevelSolution b e hW hF hc N₀ N₁ m P hx hx') ↔
      m = (-1) ^ (r+s) * (N₀ - N₁) :=
  (SourcedLevel.solution_gl b e hW hF hc N₀ N₁ (l := 0) fun _ => rfl).trans (and_iff_left rfl)

end Level

section Pole

variable {n α : Type} [Fintype n] [DecidableEq n] [Fintype α] (b : Module.Basis α ℂ (Matrix n n ℂ))

/-- There is no matter in the bulk: the basis of the representation zero. -/
abbrev noMatter (n : Type) [Fintype n] [DecidableEq n] :
    Module.Basis Empty ℂ (⊥ : LieSubmodule ℂ (Matrix n n ℂ) (Matrix n n ℂ)) := .empty _

/-- **The bulk without its Chern–Simons terms**, `½ b[c, c]` on `ℂ²`, is a theory. -/
theorem bulk_consistent :
    (ChiralSurface.bulk α Empty 1 0).Consistent (GaugeTheory.density b (noMatter n) 0) :=
  SourcedLevel.consistent_matter b (noMatter n) (K₀ := matrixForm 1 0) (isLevel_matrixForm 1 0)
    (ChernSimons.matrixForm_nondegenerate one_ne_zero (by simp)) fun y => by
      rw [show LieModule.toEnd ℂ (Matrix n n ℂ) _ y = 0 from
        LinearMap.ext fun _ => Subsingleton.elim _ _]
      simp

variable [Nonempty n] (N₀ N₁ : ℕ) (a m : ℂ) {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)
  {x k : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hk : k ∈ P.ideal) (hk' : P.parity k = k)

/-- **The coupling of the bulk** `ℂ_w × ℂ_z`: the terms `½ b[c, c] ⊗ x` and `½ a tr(c ∂_w c) ⊗ k`,
the term `½ m tr(c ∂_w c) ⊗ x` whose coefficient is the field `e`, and the terms with the second
pair of fields, as in `SourcedLevel.density`. With the source below `e` stands for `-ħ x / z`. So
the level is `a k - m ħ x² / z`. -/
abbrev poleBulk := (intoSourced Unit (ChiralSurface.bulk α Empty 1 0)).space
    ((ChiralSurface.bulk α Empty 1 0).coupling P
      (GaugeTheory.chernSimons_even b (matrixForm a 0) 0) hk hk') +
  SourcedLevel.bulkCoupling b (noMatter n) (zero_mem _) (bulk_consistent b) (isLevel_matrixForm m 0)
    hx hx'

/-- **The coupling on the surface** `z = 0`: `N₀` `βγ` systems and `N₁` chiral fermions in `ℂ^n`,
and the source `ħ x` of the field `e`. -/
abbrev poleSurface := SourcedLevel.defectCoupling Empty 1 0 b (flavors n N₀ N₁)
  (flavors_even N₀ N₁) hx hx' (k := P.hbar * x) (by rw [map_mul, P.even, hx'])

/-- These couplings are a solution. -/
abbrev IsPoleSolution : Prop :=
  Defect.Solution (sourced Unit (ChiralSurface.bulk α Empty 1 0))
    (cotangent 1 0 (flavorParity n N₀ N₁)) one_pos one_pos (SourcedLevel.compatible α Empty 1 0) P
      (poleBulk b a m P hx hx' hk hk') (poleSurface b N₀ N₁ P hx hx')

/-- **Chiral matter needs a pole of the level**, with the coefficient `(N₀ - N₁) ħ x²`. The constant
part `a k` of the level is arbitrary. -/
theorem pole_iff : (∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x k : R)
    (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hk : k ∈ P.ideal) (hk' : P.parity k = k),
      IsPoleSolution b N₀ N₁ a m P hx hx' hk hk') ↔ m = N₁ - N₀ := by
  -- the constant part does not matter
  have h {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x k : R} (hx : x ∈ P.ideal)
      (hx' : P.parity x = x) (hk : k ∈ P.ideal) (hk' : P.parity k = k) :
      IsPoleSolution b N₀ N₁ a m P hx hx' hk hk' ↔
        IsLevelSolution (r := 1) (s := 0) (W := 0) b (noMatter n) (zero_mem _) (bulk_consistent b)
          one_pos N₀ N₁ m P hx hx' :=
    SourcedLevel.solution_add_iff (r := 1) (s := 0) (W := 0) b (noMatter n) (zero_mem _)
      (bulk_consistent b) (isLevel_matrixForm m 0) (flavors n N₀ N₁) (flavors_even N₀ N₁) one_pos
        hx hx' _ (GaugeTheory.chernSimons_base b (matrixForm a 0) 0)
          (GaugeTheory.chernSimons_even b (matrixForm a 0) 0) (by
            rw [GaugeTheory.charge_chernSimons (noMatter n) (isLevel_matrixForm a 0).invariant,
              PairingData.localClass_derivative]) hk hk'
  refine Iff.trans ?_ ((level_iff (r := 1) (s := 0) (W := 0) b (noMatter n) (zero_mem _)
    (bulk_consistent b) one_pos N₀ N₁ m).trans (Eq.congr_right (by ring)))
  constructor
  · intro H R _ _ P x hx hx'
    exact (h P hx hx' (zero_mem _) (map_zero _)).mp (H R P x 0 hx hx' (zero_mem _) (map_zero _))
  · intro H R _ _ P x k hx hx' hk hk'
    exact (h P hx hx' hk hk').mpr (H R P x hx hx')

/-- **One chiral fermion**: the master equation of the theory with the level `a k - ħ x² / z`. -/
theorem fermion_master (L : ℝ) (hL : 0 < L) :
    Defect.Master _ _ P (poleBulk b a 1 P hx hx' hk hk') (poleSurface b 0 1 P hx hx') L :=
  ((pole_iff b 0 1 a 1).mpr (by simp) R P x k hx hx' hk hk').master (cotangent_compatible _ _ _) L
    hL

end Pole

end DefectExamples
end
