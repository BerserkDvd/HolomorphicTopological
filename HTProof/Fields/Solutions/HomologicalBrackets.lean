module

public import HTProof.Fields.Solutions.HomologicalField

/-!
# The differential and the brackets of a homological vector field

Layer F, for statement D5 of `SPEC.md`. Let `D` be a homological vector field on the formal
space of the couplings of a theory `F`, for example the vector field at a solution. Its derivatives
at the coupling zero are operations on the interactions with coefficients in the parameters.

An interaction `X` has the **degree** `m` if its total parity, of the letters and of the
coefficients, is `H+T+1+m` (`HasDegree`). So the values of the vector field have the degree zero,
and the couplings have the degree one, modulo two. For interactions `X`, `Y`, `Z` of the degrees
`m`, `n`, `l` the operations are

* the **differential** `d X`, of the degree `m + 1` (`differential`),
* the **bracket** `[X, Y]`, of the degree `m + n` (`bracket`),
* the **triple operation** `T(X, Y, Z)`, of the degree `m + n + l + 1` (`triple`).

They are defined on all elements by linearity. The bracket and the triple operation contain signs,
so that the bracket is graded antisymmetric. The formulas for the vector field at small couplings,
and the identities, are in `HomologicalIdentities.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Koszul TensorProduct OddExtension
open Quantum (Change transport)
open scoped Classical

/-! ### The degree -/

namespace Operator.PairingData

variable {ν : Type} {H T : ℕ} {F : PairingData ν H T} {R : Type} [Ring R] [Algebra ℂ R]
  {P : Parameters R} {m n l : ℕ} {X : In F.odd H ⊗[ℂ] R} {W : Type*} [AddCommGroup W] [Module ℂ W]

variable (F P) in
/-- **An interaction of the degree `m`**: its total parity is `H+T+1+m`. The values of the vector
field have the degree zero, and the couplings have the degree one, modulo two. -/
abbrev HasDegree (m : ℕ) (X : In F.odd H ⊗[ℂ] R) : Prop := F.homogeneous P (H+T+(m+1)) X

variable (F P) in
/-- The projection to the interactions of the degree `m`. -/
abbrev degreePart (m : ℕ) : In F.odd H ⊗[ℂ] R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  F.parityPart P (H+T+(m+1))

/-- A sum over the two degrees, for an element of the degree `m`. -/
theorem sum_degreePart (hX : F.HasDegree P m X) (f : Fin 2 → (In F.odd H ⊗[ℂ] R →ₗ[ℂ] W)) :
    ∑ i : Fin 2, f i (F.degreePart P i X) = f ⟨m % 2, Nat.mod_lt _ two_pos⟩ X := by
  refine (Fintype.sum_eq_single ⟨m % 2, Nat.mod_lt _ two_pos⟩ fun i hi => ?_).trans ?_
  · have h1 : Even (H+T+(m+1)) ↔ ¬Even (H+T+(i.val+1)) := by
      have h2 : i.val ≠ m % 2 := fun h => hi (Fin.ext h)
      have h3 := i.isLt
      rw [Nat.even_iff, Nat.even_iff]
      omega
    rw [homogeneous.part_ne hX, map_zero]
    by_cases h2 : Even (H+T+(i.val+1))
    · rw [h2.neg_one_pow, (Nat.not_even_iff_odd.mp fun h => h1.mp h h2).neg_one_pow]
    · rw [(Nat.not_even_iff_odd.mp h2).neg_one_pow, (h1.mpr h2).neg_one_pow, neg_neg]
  · refine congrArg _ (homogeneous.part (homogeneous.congr hX (neg_one_pow_congr ?_)))
    rw [Nat.even_iff, Nat.even_iff]
    dsimp only
    omega

/-- **Two linear maps are equal**, if they are equal on the interactions of all degrees. -/
theorem degree_ext {A B : In F.odd H ⊗[ℂ] R →ₗ[ℂ] W}
    (h : ∀ (m : ℕ) X, F.HasDegree P m X → A X = B X) : A = B :=
  homogeneous_ext (F := F) (P := P) (H+T+1) fun m X hX =>
    h m X (homogeneous.congr hX (neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)))

end Operator.PairingData

/-! ### The operations -/

namespace HomologicalField

open FormalFunction Operator.PairingData

variable {ν : Type} {H T : ℕ} {F : PairingData ν H T} {R V : Type} [Ring R] [Algebra ℂ R]
  [Ring V] [Algebra ℂ V] {P : Parameters R} {Q : Parameters V} (D : HomologicalField F P)

/-- **The differential** `d X` of the interactions: the derivative of the vector field at the
coupling zero in the direction `X`. -/
def differential : In F.odd H ⊗[ℂ] R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  eval 0 ∘ₗ derivative.flip D.function

theorem differential_eq (X : In F.odd H ⊗[ℂ] R) :
    D.differential X = eval 0 (derivative X D.function) := rfl

/-- The second derivatives of the vector field at the coupling zero. -/
def secondDerivative :
    In F.odd H ⊗[ℂ] R →ₗ[ℂ] In F.odd H ⊗[ℂ] R →ₗ[ℂ] In F.odd H ⊗[ℂ] R where
  toFun X := eval 0 ∘ₗ derivative X ∘ₗ derivative.flip D.function
  map_add' X Y := by rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c X := by rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul]; rfl

theorem secondDerivative_eq (X Y : In F.odd H ⊗[ℂ] R) :
    D.secondDerivative X Y = eval 0 (derivative X (derivative Y D.function)) := rfl

/-- The third derivatives of the vector field at the coupling zero. -/
def thirdDerivative : In F.odd H ⊗[ℂ] R →ₗ[ℂ] In F.odd H ⊗[ℂ] R →ₗ[ℂ]
    In F.odd H ⊗[ℂ] R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  LinearMap.mk₂ ℂ (fun X Y => eval 0 ∘ₗ derivative X ∘ₗ derivative Y ∘ₗ derivative.flip D.function)
    (fun X Y Z => by rw [map_add, LinearMap.add_comp, LinearMap.comp_add])
    (fun c X Y => by rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul])
    (fun X Y Z => by
      rw [map_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add])
    (fun c X Y => by
      rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_smul])

theorem thirdDerivative_eq (X Y Z : In F.odd H ⊗[ℂ] R) : D.thirdDerivative X Y Z =
    eval 0 (derivative X (derivative Y (derivative Z D.function))) := rfl

/-- **The bracket** `[X, Y]` of two interactions. For interactions of the degrees `m` and `n` it is
`(-1)^((m+1) n)` times the second derivative of the vector field at the coupling zero
(`bracket_eq`). -/
def bracket : In F.odd H ⊗[ℂ] R →ₗ[ℂ] In F.odd H ⊗[ℂ] R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  ∑ i : Fin 2, ∑ j : Fin 2, (-1 : ℂ) ^ ((i.val + 1) * j.val) •
    D.secondDerivative.compl₁₂ (F.degreePart P i) (F.degreePart P j)

/-- **The triple operation** `T(X, Y, Z)` of three interactions. For interactions of the degrees
`m`, `n` and `l` it is `-(-1)^(m n + m l + n l + n)` times the third derivative of the vector field
at the coupling zero (`triple_eq`). -/
def triple : In F.odd H ⊗[ℂ] R →ₗ[ℂ] In F.odd H ⊗[ℂ] R →ₗ[ℂ]
    In F.odd H ⊗[ℂ] R →ₗ[ℂ] In F.odd H ⊗[ℂ] R :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
    (-(-1 : ℂ) ^ (i.val * j.val + i.val * k.val + j.val * k.val + j.val)) •
      (D.thirdDerivative.compl₁₂ (F.degreePart P i) (F.degreePart P j)).compr₂
        (LinearMap.lcomp ℂ _ (F.degreePart P k))

variable {m n l : ℕ} {X Y Z : In F.odd H ⊗[ℂ] R}

/-- The bracket of interactions of the degrees `m` and `n`. -/
theorem bracket_eq (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y) : D.bracket X Y =
    (-1 : ℂ) ^ ((m + 1) * n) • eval 0 (derivative X (derivative Y D.function)) := by
  have h1 : D.bracket X Y = ∑ i : Fin 2, (∑ j : Fin 2, (-1 : ℂ) ^ ((i.val + 1) * j.val) •
      D.secondDerivative.flip (F.degreePart P j Y)) (F.degreePart P i X) := by
    simp only [bracket, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LinearMap.flip_apply]
  have h2 := sum_degreePart hY fun j => (-1 : ℂ) ^ ((m % 2 + 1) * j.val) • D.secondDerivative X
  rw [h1, sum_degreePart hX fun i => ∑ j : Fin 2, (-1 : ℂ) ^ ((i.val + 1) * j.val) •
    D.secondDerivative.flip (F.degreePart P j Y)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply] at h2 ⊢
  refine h2.trans (congrArg (· • D.secondDerivative X Y) (neg_one_pow_congr ?_))
  rw [Nat.even_iff, Nat.even_iff]
  simp [Nat.mul_mod, Nat.add_mod]

/-- The triple operation of interactions of the degrees `m`, `n` and `l`. -/
theorem triple_eq (hX : F.HasDegree P m X) (hY : F.HasDegree P n Y) (hZ : F.HasDegree P l Z) :
    D.triple X Y Z = (-(-1 : ℂ) ^ (m * n + m * l + n * l + n)) •
      eval 0 (derivative X (derivative Y (derivative Z D.function))) := by
  let s (i j k : ℕ) : ℂ := -(-1) ^ (i * j + i * k + j * k + j)
  let t := D.thirdDerivative
  have h1 : D.triple X Y Z = ∑ i : Fin 2, (∑ j : Fin 2, ∑ k : Fin 2, s i j k •
      (t.flip (F.degreePart P j Y)).flip (F.degreePart P k Z)) (F.degreePart P i X) := by
    simp only [triple, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LinearMap.compr₂_apply, LinearMap.lcomp_apply, LinearMap.flip_apply]
    rfl
  have h2 := sum_degreePart hY fun j =>
    ∑ k : Fin 2, s (m % 2) j k • (t X).flip (F.degreePart P k Z)
  have h3 := sum_degreePart hZ fun k => s (m % 2) (n % 2) k • t X Y
  rw [h1, sum_degreePart hX fun i => ∑ j : Fin 2, ∑ k : Fin 2, s i j k •
      (t.flip (F.degreePart P j Y)).flip (F.degreePart P k Z)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply] at h2 h3 ⊢
  refine (h2.trans h3).trans
    (congrArg (fun c : ℂ => (-c) • t X Y Z) (neg_one_pow_congr ?_))
  rw [Nat.even_iff, Nat.even_iff]
  simp [Nat.mul_mod, Nat.add_mod]

end HomologicalField

end HTProof.Pairing
end
