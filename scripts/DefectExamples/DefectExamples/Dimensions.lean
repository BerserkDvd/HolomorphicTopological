module

public import HTProof.Defect
public import HTProof.Examples.GaugeDefect
public import HTProof.Examples.LocalOperator
import Mathlib.Algebra.Lie.Engel

/-!
# A gauge theory with a defect in every dimension

Let `L` be a nilpotent Lie algebra, and `V` and `M` nilpotent representations, all of finite
dimension. The bulk is the gauge theory of `L` with matter in `V`. There are no anomalies in any
dimension, also without topological directions.

* On every defect of positive dimension there can be matter in `M`, coupled to the gauge field of the
  bulk (`everyDimension`). The interaction on the defect is not zero if `L` does not act by zero.
* These theories give solutions over every parameter algebra (`solve`).
* An example is the adjoint representation of the Heisenberg algebra. So for all `h`, `t`, `r`, `s`
  with `h+t > 0` and `r+s > 0` there is a theory with a defect `ℂ^h × ℝ^t` in `ℂ^(h+r) × ℝ^(t+s)` and
  with a nonzero interaction of the fields on the defect with those of the bulk (`coverage`).
* At a point every invariant polynomial in the matter fields of the bulk is a consistent interaction
  (`atPoint`).
-/

@[expose] public section
noncomputable section
namespace DefectExamples

open HTProof HTProof.Pairing HTProof.Pairing.Examples Operator
open HTProof.Pairing.Defect.Intrinsic (FiniteCoupling)
open GaugeTheory (density ghost parity polynomial)
open GaugeDefect (bulk ghostMatrix matterData matterDensity repMatrix)

/-- **The interaction on the defect is not zero** if the matrices `ρ` are not zero. -/
theorem matter_ne_zero {L α β δ : Type} [LieRing L] [LieAlgebra ℂ L] [Fintype α] [Fintype δ]
    {h t r s : ℕ} (b : Module.Basis α ℂ L) {o : δ → Bool} {ρ : L →ₗ[ℂ] Matrix δ δ ℂ}
    (hρ : ∀ x i j, ρ x i j ≠ 0 → o i = o j) (h0 : ρ ≠ 0) :
    (Defect.defectTheory (bulk h t r s α β) (cotangent h t o)).localClass
      (matterDensity b ρ 0) ≠ 0 := by
  classical
  intro hz
  have h1 (i j : δ) : ghostMatrix (H := h+r) (T := t+s) (β := β) b ρ i j = 0 := by
    have h2 := (matterData (h := h) (t := t) (r := r) (s := s) (β := β) (U := 0) b hρ (zero_mem _)
      Homogeneous.zero).data.euler_momentum i
    have h3 := (Defect.defectTheory (bulk h t r s α β) (cotangent h t o)).euler_class
      (.inr (.inr i)) hz
    rw [GaugeDefect.matterDensity_eq] at h3
    exact GaugeDefect.coefficients_zero (bulk h t r s α β) o
      ((smul_eq_zero.mp (h2.symm.trans h3)).resolve_left (pow_ne_zero _ (by norm_num))) j
  refine h0 (b.ext fun a => Matrix.ext fun i j => ?_)
  have h2 := congrArg (fun x => constant _ _ (partialJet _ (.inl (.inl a)) 0 x)) (h1 i j)
  simpa [ghostMatrix, ghost, partialJet_jet] using h2

section Nilpotent

variable (L V M : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieRing.IsNilpotent L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [LieRingModule L V]
  [LieModule ℂ L V] [LieModule.IsNilpotent L V] [AddCommGroup M] [Module ℂ M]
  [FiniteDimensional ℂ M] [LieRingModule L M] [LieModule ℂ L M] [LieModule.IsNilpotent L M]
  {h t r s : ℕ}

/-- **A theory with a defect in every dimension.** In suitable bases the densities
`½ b[c, c] + b[c, X]` in the bulk and `± b[c, Y]` on the defect define a theory. The second one is
not zero if `L` does not act by zero on `M`. -/
theorem everyDimension (hd : 0 < h+t) (hc : 0 < r+s) (q : Bool) :
    ∃ (l v n : ℕ) (b : Module.Basis (Fin l) ℂ L) (e : Module.Basis (Fin v) ℂ V)
      (m : Module.Basis (Fin n) ℂ M), Defect.Intrinsic.Consistent (bulk h t r s (Fin l) (Fin v))
        (cotangent h t fun _ : Fin n => q) (density b e 0) (matterDensity b (repMatrix m) 0) ∧
      ((∃ (x : L) (y : M), ⁅x, y⁆ ≠ 0) → (Defect.defectTheory (bulk h t r s (Fin l) (Fin v))
        (cotangent h t fun _ : Fin n => q)).localClass (matterDensity b (repMatrix m) 0) ≠ 0) := by
  obtain ⟨l, v, b, e, hB⟩ := exists_gauge_nilpotent (H := h+r) (T := t+s) (by omega) L V
  obtain ⟨n, m, hE⟩ := exists_gaugeDefect_nilpotent b e (zero_mem _) hB hc hd M q
  exact ⟨l, v, n, b, e, m, hE, fun ⟨x, y, hy⟩ => matter_ne_zero b (fun _ _ _ _ => rfl) fun h0 =>
    GaugeDefect.repMatrix_ne m hy (by rw [h0, LinearMap.zero_apply])⟩

/-- **The solutions** over every parameter algebra, for every even coefficient `x` in its ideal. The
existence theorem, the master equation and the operations on the interactions of the defect follow
from `Defect.Solution`. -/
theorem solve (hd : 0 < h+t) (hc : 0 < r+s) (q : Bool) :
    ∃ (l v n : ℕ) (b : Module.Basis (Fin l) ℂ L) (e : Module.Basis (Fin v) ℂ V)
      (m : Module.Basis (Fin n) ℂ M)
      (hF : Homogeneous (bulk h t r s (Fin l) (Fin v)).odd (h+r+(t+s)) (density b e 0))
      (hE : Homogeneous (Defect.defectTheory (bulk h t r s (Fin l) (Fin v))
        (cotangent h t fun _ : Fin n => q)).odd (h+t) (matterDensity b (repMatrix m) 0)),
      ∀ {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R} (hx : x ∈ P.ideal)
        (hx' : P.parity x = x), Defect.Solution (bulk h t r s (Fin l) (Fin v))
          (cotangent h t fun _ : Fin n => q) hd hc (cotangent_compatible _ _ _) P
            (PairingData.coupling _ P hF hx hx') (.ofSmall (PairingData.coupling _ P hE hx hx')) := by
  obtain ⟨l, v, n, b, e, m, he, -⟩ := everyDimension L V M hd hc q
  obtain ⟨_, _, hG, hA, hF, hE, -⟩ := id he
  exact ⟨l, v, n, b, e, m, hF, hE, fun P _ hx hx' =>
    Defect.fromDensity he hd hc hG hA hF hE P hx hx'⟩

end Nilpotent

/-- The Heisenberg algebra, with a basis `x`, `y`, `z` such that `[x, y] = z` and `z` is central. -/
def Heisenberg : Type := Fin 3 → ℂ

namespace Heisenberg

instance : AddCommGroup Heisenberg := inferInstanceAs (AddCommGroup (Fin 3 → ℂ))
instance : Module ℂ Heisenberg := inferInstanceAs (Module ℂ (Fin 3 → ℂ))
instance : FiniteDimensional ℂ Heisenberg := inferInstanceAs (FiniteDimensional ℂ (Fin 3 → ℂ))
instance : Bracket Heisenberg Heisenberg :=
  ⟨fun x y i => if i = 2 then x 0 * y 1 - x 1 * y 0 else 0⟩

theorem bracket_apply (x y : Heisenberg) (i : Fin 3) :
    ⁅x, y⁆ i = if i = 2 then x 0 * y 1 - x 1 * y 0 else 0 := rfl

theorem add_apply (x y : Heisenberg) (i : Fin 3) : (x + y) i = x i + y i := rfl

theorem smul_apply (a : ℂ) (x : Heisenberg) (i : Fin 3) : (a • x) i = a * x i := rfl

theorem zero_apply (i : Fin 3) : (0 : Heisenberg) i = 0 := rfl

instance : LieRing Heisenberg where
  add_lie x y z := funext fun i => by
    simp only [bracket_apply, add_apply]; split_ifs <;> ring
  lie_add x y z := funext fun i => by
    simp only [bracket_apply, add_apply]; split_ifs <;> ring
  lie_self x := funext fun i => by
    simp only [bracket_apply, zero_apply]; split_ifs <;> ring
  leibniz_lie x y z := funext fun i => by simp [bracket_apply, add_apply]

instance : LieAlgebra ℂ Heisenberg where
  lie_smul a x y := funext fun i => by
    simp only [bracket_apply, smul_apply]; split_ifs <;> ring

/-- `ad x` squares to zero, so the algebra is nilpotent by Engel's theorem. -/
instance : LieRing.IsNilpotent Heisenberg :=
  (LieAlgebra.isNilpotent_iff_forall (R := ℂ)).mpr fun x => ⟨2, LinearMap.ext fun y =>
    funext fun i => by simp [pow_two, bracket_apply, zero_apply]⟩

theorem exists_bracket_ne : ∃ x y : Heisenberg, ⁅x, y⁆ ≠ 0 :=
  ⟨fun i => if i = 0 then 1 else 0, fun i => if i = 1 then 1 else 0, fun h => by
    simpa using ((bracket_apply _ _ 2).symm.trans (congrFun h 2)).trans (zero_apply 2)⟩

end Heisenberg

/-- **For all dimensions of the bulk and of the defect with `h+t > 0` there is a theory with a
nonzero interaction on the defect**, for example with matter in the adjoint representation of the
Heisenberg algebra in the bulk and on the defect. -/
theorem coverage (h t r s : ℕ) (hd : 0 < h+t) (hc : 0 < r+s) (q : Bool) :
    ∃ (l v n : ℕ) (b : Module.Basis (Fin l) ℂ Heisenberg) (e : Module.Basis (Fin v) ℂ Heisenberg)
      (m : Module.Basis (Fin n) ℂ Heisenberg),
      Defect.Intrinsic.Consistent (bulk h t r s (Fin l) (Fin v)) (cotangent h t fun _ : Fin n => q)
        (density b e 0) (matterDensity b (repMatrix m) 0) ∧
      (Defect.defectTheory (bulk h t r s (Fin l) (Fin v))
        (cotangent h t fun _ : Fin n => q)).localClass (matterDensity b (repMatrix m) 0) ≠ 0 := by
  obtain ⟨l, v, n, b, e, m, he, hm⟩ := everyDimension Heisenberg Heisenberg Heisenberg hd hc q
  exact ⟨l, v, n, b, e, m, he, hm Heisenberg.exists_bracket_ne⟩

/-- **Operators at a point.** Let `V` be a representation of `L`, with bases `b` of `L` and `e` of `V`
in which the gauge theory with matter in `V` is consistent, for example those of `everyDimension`. A
polynomial `f(X)` in the matter fields at a point defines a theory if and only if it is
invariant. -/
theorem atPoint {L V α β : Type} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
    [LieRingModule L V] [Fintype α] [Fintype β] {r s : ℕ} (b : Module.Basis α ℂ L)
    (e : Module.Basis β ℂ V) (hB : (cotangent (0+r) (0+s) (parity α β)).Consistent (density b e 0))
    (hc : 0 < r+s) (f : MvPolynomial β ℂ) :
    Defect.Oriented.Consistent (h := 0) (t := 0) (cotangent (0+r) (0+s) (parity α β))
        (density b e 0) (Defect.Oriented.restrictOp _ (polynomial f)) ↔
      ∀ a, ∑ i, (∑ j, MvPolynomial.C (e.repr ⁅b a, e j⁆ i) * MvPolynomial.X j) *
        MvPolynomial.pderiv i f = 0 :=
  LocalOperator.gauge_function b e hc (zero_mem _) hB Even.zero f

end DefectExamples
