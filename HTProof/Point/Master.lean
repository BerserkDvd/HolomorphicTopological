module

public import HTProof.Point.Variables
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Fields, antifields and the master equation

The case `H = T = 0`. Every field `φ^a` of parity `|a|` has an antifield
`φ*_a` of the opposite parity. On the polynomials in both kinds of variables the operator of
Batalin and Vilkovisky is `Δ = ∑ (-1)^|a| ∂/∂φ^a ∂/∂φ*_a`, with left derivatives. Its square is zero
(`laplacian_sq`), and its failure to be a derivation is the antibracket (`laplacian_mul`).

For an even polynomial `S`, the action, put `∇ x = ∂ x + (∂S) x / ħ`. This is the derivative of
`e^(S/ħ) x`, divided by `e^(S/ħ)`. The operator `twisted ħ S = ħ ∑ (-1)^|a| ∇_a ∇*_a` is therefore
`ħ e^(-S/ħ) Δ e^(S/ħ)`. Its square is zero for every `S` (`twisted_sq`), and

  `twisted ħ S x = ħ Δ x + {S, x} + ħ⁻¹ η(S) x`,   `η(S) = ħ Δ S + ½ {S, S}`   (`twisted_apply`).

So `Δ e^(S/ħ) = 0` is the quantum master equation `η(S) = 0`. The map `η` squares to zero:
`ħ Δ η(S) + {S, η(S)} = 0` for every `S` (`master_square`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Point

open Pairing.Koszul (negOne_sq)
open Pairing.Operator
open IsNilpotent (exp exp_eq_sum map_exp isUnit_exp)
open scoped Classical

/-- The derivative of the exponential of a nilpotent element which commutes with its derivative. -/
theorem derivative_exp {A F : Type*} [Ring A] [Module ℚ A] [FunLike F A A]
    [AddMonoidHomClass F A A] {D : F} {x : A} (hn : IsNilpotent x) (h1 : D 1 = 0)
    (hD : ∀ y, D (x * y) = D x * y + x * D y) (hx : Commute x (D x)) :
    D (exp x) = D x * exp x := by
  have key (n : ℕ) : D (x ^ (n + 1)) = ((n + 1 : ℕ) : ℚ) • (D x * x ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' x (n + 1), hD, ih, mul_smul_comm, ← mul_assoc x, hx.eq, mul_assoc, ← pow_succ']
      push_cast
      module
  obtain ⟨k, hk⟩ := hn
  conv_rhs => rw [exp_eq_sum hk, Finset.mul_sum]
  rw [exp_eq_sum (k := k + 1) (pow_eq_zero_of_le k.le_succ hk), Finset.sum_range_succ', map_add,
    map_sum, pow_zero, map_rat_smul, h1, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_rat_smul, key, smul_smul, mul_smul_comm, Nat.factorial_succ]
  congr 1
  push_cast
  field_simp

section Covariant

variable {ι : Type} {odd : ι → Bool} (ħ : ℂ) (S : Poly odd)

/-- The derivative of `e^(S/ħ) x`, divided by `e^(S/ħ)`. -/
def cov (i : ι) : Poly odd →ₗ[ℂ] Poly odd :=
  pd odd i + ħ⁻¹ • LinearMap.mulLeft ℂ (pd odd i S)

theorem cov_apply (i : ι) (x : Poly odd) :
    cov ħ S i x = pd odd i x + ħ⁻¹ • (pd odd i S * x) := rfl

variable {S}

/-- The covariant derivatives commute up to the sign of the product of their parities. -/
theorem cov_comm (hS : Homogeneous odd 0 S) (i j : ι) (x : Poly odd) :
    cov ħ S i (cov ħ S j x) = (-1 : ℂ) ^ (par odd i * par odd j) • cov ħ S j (cov ħ S i x) := by
  have hi := pd_homogeneous i hS
  have hj := pd_homogeneous j hS
  rw [zero_add] at hi hj
  simp only [cov_apply, map_add, map_smul, pd_mul_homogeneous _ hi, pd_mul_homogeneous _ hj,
    smul_add, ← mul_assoc, homogeneous_commute hi hj, smul_mul_assoc]
  rw [pd_comm odd i j x, pd_comm odd i j S, mul_comm (par odd j) (par odd i)]
  simp only [smul_smul, smul_mul_assoc, mul_comm _ ħ⁻¹, mul_left_comm _ ħ⁻¹, negOne_sq, mul_one]
  abel

/-- The rational numbers act through the complex numbers. Mathlib's exponential needs this. -/
scoped instance rationalPoly : Module ℚ (Poly odd) := Module.compHom _ (algebraMap ℚ ℂ)

/-- The covariant derivative is the derivative of `e^(S/ħ) x`, divided by `e^(S/ħ)`. For a
polynomial the exponential is defined if `S` is nilpotent. -/
theorem pd_exp_mul (hS : Homogeneous odd 0 S) (hn : IsNilpotent S) (i : ι) (x : Poly odd) :
    pd odd i (exp (ħ⁻¹ • S) * x) = exp (ħ⁻¹ • S) * cov ħ S i x := by
  have hT : Homogeneous odd 0 (ħ⁻¹ • S) := hS.smul _
  have hE : Homogeneous odd 0 (exp (ħ⁻¹ • S)) := by
    rw [Homogeneous, map_exp (hn.smul _), hT, pow_zero, one_smul, one_smul]
  have he := derivative_exp (D := pd odd i) (hn.smul ħ⁻¹) (pd_one odd i)
    (fun y => by rw [pd_mul_homogeneous i hT, mul_zero, pow_zero, one_smul])
    ((homogeneous_commute hT (pd_homogeneous i hT)).trans (by simp))
  rw [pd_mul_homogeneous i hE, he, homogeneous_commute (pd_homogeneous i hT) hE, cov_apply,
    map_smul]
  simp only [mul_zero, pow_zero, one_smul, mul_add, mul_assoc, smul_mul_assoc, mul_smul_comm]
  exact add_comm _ _

end Covariant

variable {κ : Type} (o : κ → Bool)

/-- The parities of the fields `φ^a`, with index `Sum.inl a`, and of their antifields `φ*_a`, with
index `Sum.inr a`. -/
def withAnti : κ ⊕ κ → Bool := Sum.elim o fun a => !o a

theorem withAnti_inl (a : κ) : withAnti o (.inl a) = o a := rfl

theorem withAnti_inr (a : κ) : withAnti o (.inr a) = !o a := rfl

/-- The polynomials in the fields and the antifields. -/
abbrev Full := Poly (withAnti o)

theorem par_anti (a : κ) : par (withAnti o) (.inr a) + par o a = 1 := by
  change (!o a).toNat + (o a).toNat = 1
  cases o a <;> rfl

theorem par_mul_anti (a : κ) : par (withAnti o) (.inl a) * par (withAnti o) (.inr a) = 0 := by
  change (o a).toNat * (!o a).toNat = 0
  cases o a <;> rfl

/-- An antisymmetric double sum vanishes. -/
theorem sum_antisymm {κ M : Type*} [Fintype κ] [AddCommGroup M] [Module ℂ M] (f : κ → κ → M)
    (h : ∀ a b, f a b = -f b a) : ∑ a, ∑ b, f a b = 0 := by
  have h₁ : ∑ a, ∑ b, f a b = -∑ a, ∑ b, f a b := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => h b a
  have h₂ : (2 : ℂ) • ∑ a, ∑ b, f a b = 0 := by
    rw [two_smul]
    nth_rw 1 [h₁]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero

variable [Fintype κ]

/-- The operator of Batalin and Vilkovisky, `Δ = ∑ (-1)^|a| ∂/∂φ^a ∂/∂φ*_a`. -/
def laplacian : Full o →ₗ[ℂ] Full o :=
  ∑ a, (-1 : ℂ) ^ par o a • pd (withAnti o) (.inl a) ∘ₗ pd (withAnti o) (.inr a)

theorem laplacian_apply (x : Full o) : laplacian o x =
    ∑ a, (-1 : ℂ) ^ par o a • pd (withAnti o) (.inl a) (pd (withAnti o) (.inr a) x) := by
  simp [laplacian]

variable {o}

/-- `ħ e^(-S/ħ) Δ e^(S/ħ)`, written with covariant derivatives. -/
def twisted (ħ : ℂ) (S : Full o) : Full o →ₗ[ℂ] Full o :=
  ħ • ∑ a, (-1 : ℂ) ^ par o a • cov ħ S (.inl a) ∘ₗ cov ħ S (.inr a)

variable (ħ : ℂ) {S : Full o}

theorem twisted_cov (x : Full o) : twisted ħ S x =
    ħ • ∑ a, (-1 : ℂ) ^ par o a • cov ħ S (.inl a) (cov ħ S (.inr a) x) := by
  simp [twisted]

/-- For nilpotent `S` the operator `twisted ħ S` is `ħ e^(-S/ħ) Δ e^(S/ħ)`. -/
theorem laplacian_exp_mul (hħ : ħ ≠ 0) (hS : Homogeneous (withAnti o) 0 S) (hn : IsNilpotent S)
    (x : Full o) : laplacian o (exp (ħ⁻¹ • S) * x) = ħ⁻¹ • (exp (ħ⁻¹ • S) * twisted ħ S x) := by
  rw [laplacian_apply, twisted_cov, mul_smul_comm, inv_smul_smul₀ hħ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_exp_mul ħ hS hn, pd_exp_mul ħ hS hn, mul_smul_comm]

/-- The operator `ħ e^(-S/ħ) Δ e^(S/ħ)` squares to zero, for every even `S`. So `Δ` and
the map `η` square to zero (`laplacian_sq`, `master_square`). -/
theorem twisted_sq (hS : Homogeneous (withAnti o) 0 S) (x : Full o) :
    twisted ħ S (twisted ħ S x) = 0 := by
  have h (a b : κ) (y : Full o) :
      cov ħ S (.inl a) (cov ħ S (.inr a) (cov ħ S (.inl b) (cov ħ S (.inr b) y))) =
        -cov ħ S (.inl b) (cov ħ S (.inr b) (cov ħ S (.inl a) (cov ħ S (.inr a) y))) := by
    rw [cov_comm ħ hS (.inr a) (.inl b), cov_comm ħ hS (.inr a) (.inr b)]
    simp only [map_smul]
    rw [cov_comm ħ hS (.inl a) (.inl b), cov_comm ħ hS (.inl a) (.inr b)]
    simp only [map_smul, smul_smul]
    convert neg_one_smul ℂ _ using 2
    change (-1 : ℂ) ^ ((!o a).toNat * (o b).toNat) * ((-1) ^ ((!o a).toNat * (!o b).toNat) *
      ((-1) ^ ((o a).toNat * (o b).toNat) * (-1) ^ ((o a).toNat * (!o b).toNat))) = -1
    cases o a <;> cases o b <;> simp
  rw [twisted_cov, twisted_cov]
  simp only [map_smul, map_sum, Finset.smul_sum]
  refine sum_antisymm _ fun a b => ?_
  rw [h a b]
  simp only [smul_neg, smul_smul]
  congr 2
  ring

theorem cov_zero {ι : Type} {odd : ι → Bool} (i : ι) : cov ħ (0 : Poly odd) i = pd odd i := by
  ext x
  rw [cov_apply, map_zero, zero_mul, smul_zero, add_zero]

/-- **The operator `Δ` squares to zero.** -/
theorem laplacian_sq (x : Full o) : laplacian o (laplacian o x) = 0 := by
  have h (y : Full o) : twisted 1 (0 : Full o) y = laplacian o y := by
    rw [twisted_cov, laplacian_apply, one_smul]
    simp only [cov_zero]
  rw [← h, ← h, twisted_sq 1 .zero]

/-- The antibracket. For `x` of parity `k` it is `(-1)^k {x, y}`, if `{x, y}` is the antibracket for
which `Δ(x y) = Δ(x) y + (-1)^k x Δ(y) + (-1)^k {x, y}`. For even `x` it is `{x, y}`. -/
def antibracket (x y : Full o) : Full o := ∑ a, (-1 : ℂ) ^ par o a •
  (pd (withAnti o) (.inl a) (twist (withAnti o) (par (withAnti o) (.inr a)) x) *
      pd (withAnti o) (.inr a) y +
    pd (withAnti o) (.inr a) (twist (withAnti o) (par o a) x) * pd (withAnti o) (.inl a) y)

/-- **The antibracket is the failure of `Δ` to be a derivation.** -/
theorem laplacian_mul (x y : Full o) : laplacian o (x * y) =
    laplacian o x * y + reflectFields (withAnti o) 0 x * laplacian o y + antibracket x y := by
  have h (a : κ) : pd (withAnti o) (.inl a) (pd (withAnti o) (.inr a) (x * y)) =
      pd (withAnti o) (.inl a) (pd (withAnti o) (.inr a) x) * y +
        reflectFields (withAnti o) 0 x * pd (withAnti o) (.inl a) (pd (withAnti o) (.inr a) y) +
        (pd (withAnti o) (.inl a) (twist (withAnti o) (par (withAnti o) (.inr a)) x) *
            pd (withAnti o) (.inr a) y +
          pd (withAnti o) (.inr a) (twist (withAnti o) (par o a) x) *
            pd (withAnti o) (.inl a) y) := by
    have h₁ : par (withAnti o) (.inl a) + par (withAnti o) (.inr a) = 1 := by
      rw [add_comm]; exact par_anti o a
    rw [pd_mul, map_add, pd_mul, pd_mul, twist_pd, par_mul_anti, pow_zero, one_smul, twist_twist,
      h₁, twist_succ, twist_zero]
    change _ = _ + (_ + pd (withAnti o) (.inr a)
      (twist (withAnti o) (par (withAnti o) (.inl a)) x) * _)
    abel
  simp only [laplacian_apply, h, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, antibracket]

/-- For an even polynomial `S`. -/
theorem antibracket_even (hS : Homogeneous (withAnti o) 0 S) (x : Full o) :
    antibracket S x = ∑ a, (-1 : ℂ) ^ par o a •
      (pd (withAnti o) (.inl a) S * pd (withAnti o) (.inr a) x +
        pd (withAnti o) (.inr a) S * pd (withAnti o) (.inl a) x) := by
  simp only [antibracket, twist_homogeneous _ hS, mul_zero, pow_zero, one_smul]

theorem antibracket_self (hS : Homogeneous (withAnti o) 0 S) :
    (2 : ℂ)⁻¹ • antibracket S S = ∑ a, (-1 : ℂ) ^ par o a •
      (pd (withAnti o) (.inl a) S * pd (withAnti o) (.inr a) S) := by
  rw [antibracket_even hS, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := homogeneous_commute (pd_homogeneous (.inr a) hS) (pd_homogeneous (.inl a) hS)
  rw [zero_add, zero_add, mul_comm (par _ _), par_mul_anti, pow_zero, one_smul] at h
  rw [h, ← two_smul ℂ, smul_smul, smul_smul]
  congr 1
  ring

/-- The left side `η(S) = ħ Δ S + ½ {S, S}` of the quantum master equation. -/
def master (S : Full o) : Full o := ħ • laplacian o S + (2 : ℂ)⁻¹ • antibracket S S

theorem twisted_apply (hħ : ħ ≠ 0) (hS : Homogeneous (withAnti o) 0 S) (x : Full o) :
    twisted ħ S x = ħ • laplacian o x + antibracket S x + ħ⁻¹ • (master ħ S * x) := by
  have h (a : κ) : cov ħ S (.inl a) (cov ħ S (.inr a) x) =
      pd (withAnti o) (.inl a) (pd (withAnti o) (.inr a) x) +
        ħ⁻¹ • (pd (withAnti o) (.inl a) S * pd (withAnti o) (.inr a) x +
          pd (withAnti o) (.inr a) S * pd (withAnti o) (.inl a) x) +
        (ħ⁻¹ • (pd (withAnti o) (.inl a) (pd (withAnti o) (.inr a) S) * x) +
          (ħ⁻¹ * ħ⁻¹) • (pd (withAnti o) (.inl a) S * pd (withAnti o) (.inr a) S * x)) := by
    have hi := pd_homogeneous (.inr a) hS
    rw [zero_add] at hi
    rw [cov_apply, cov_apply, map_add, map_smul, pd_mul_homogeneous _ hi, par_mul_anti, pow_zero,
      one_smul, mul_add, mul_smul_comm, ← mul_assoc]
    module
  rw [twisted_cov, master, antibracket_self hS, antibracket_even hS, laplacian_apply,
    laplacian_apply]
  simp only [h, add_mul, smul_mul_assoc, Finset.smul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [smul_add, smul_smul]
  have e₁ (z : ℂ) : ħ * (z * ħ⁻¹) = z := by field_simp
  have e₂ (z : ℂ) : ħ * (z * (ħ⁻¹ * ħ⁻¹)) = ħ⁻¹ * z := by field_simp
  have e₃ (z : ℂ) : ħ⁻¹ * (ħ * z) = z := by field_simp
  simp only [e₁, e₂, e₃]

theorem laplacian_one : laplacian o 1 = 0 := by
  rw [laplacian_apply]
  simp only [pd_one, map_zero, smul_zero, Finset.sum_const_zero]

theorem antibracket_one (x : Full o) : antibracket x 1 = 0 := by
  simp only [antibracket, pd_one, mul_zero, add_zero, smul_zero, Finset.sum_const_zero]

/-- **The quantum master equation.** The quantum master equation says that `Δ e^(S/ħ)` vanishes. -/
theorem twisted_one (hħ : ħ ≠ 0) (hS : Homogeneous (withAnti o) 0 S) :
    twisted ħ S 1 = ħ⁻¹ • master ħ S := by
  rw [twisted_apply ħ hħ hS, laplacian_one, antibracket_one, smul_zero, zero_add, zero_add,
    mul_one]

/-- For nilpotent `S`: `Δ e^(S/ħ) = ħ⁻² e^(S/ħ) η(S)`. -/
theorem laplacian_exp (hħ : ħ ≠ 0) (hS : Homogeneous (withAnti o) 0 S) (hn : IsNilpotent S) :
    laplacian o (exp (ħ⁻¹ • S)) = ħ⁻¹ • ħ⁻¹ • (exp (ħ⁻¹ • S) * master ħ S) := by
  have h := laplacian_exp_mul ħ hħ hS hn 1
  rwa [mul_one, twisted_one ħ hħ hS, mul_smul_comm] at h

/-- For nilpotent `S`: `Δ e^(S/ħ) = 0` if and only if `η(S) = 0`. -/
theorem laplacian_exp_iff (hħ : ħ ≠ 0) (hS : Homogeneous (withAnti o) 0 S) (hn : IsNilpotent S) :
    laplacian o (exp (ħ⁻¹ • S)) = 0 ↔ master ħ S = 0 := by
  rw [laplacian_exp ħ hħ hS hn, smul_eq_zero_iff_right (inv_ne_zero hħ),
    smul_eq_zero_iff_right (inv_ne_zero hħ), (isUnit_exp (hn.smul _)).mul_right_eq_zero]

theorem laplacian_homogeneous {k : ℕ} {x : Full o} (hx : Homogeneous (withAnti o) k x) :
    Homogeneous (withAnti o) (k + 1) (laplacian o x) := by
  rw [laplacian_apply]
  refine .sum _ fun a _ => .smul _ ?_
  have h := pd_homogeneous (.inl a) (pd_homogeneous (.inr a) hx)
  rwa [add_assoc, show par (withAnti o) (.inr a) + par (withAnti o) (.inl a) = 1 from
    par_anti o a] at h

theorem master_homogeneous (hS : Homogeneous (withAnti o) 0 S) :
    Homogeneous (withAnti o) 1 (master ħ S) := by
  refine .add (.smul _ ?_) ?_
  · simpa using laplacian_homogeneous hS
  · rw [antibracket_self hS]
    refine .sum _ fun a _ => .smul _ ?_
    have h := (pd_homogeneous (.inl a) hS).mul (pd_homogeneous (.inr a) hS)
    rwa [zero_add, zero_add, add_comm, show par (withAnti o) (.inr a) + par (withAnti o) (.inl a) =
      1 from par_anti o a] at h

theorem odd_mul_self {ι : Type} {odd : ι → Bool} {x : Poly odd} (hx : Homogeneous odd 1 x) :
    x * x = 0 := by
  have h := homogeneous_commute hx hx
  rw [mul_one, pow_one, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

private theorem master_square_ne (hħ : ħ ≠ 0) (hS : Homogeneous (withAnti o) 0 S) :
    ħ • laplacian o (master ħ S) + antibracket S (master ħ S) = 0 := by
  have h := twisted_sq ħ hS 1
  rw [twisted_one ħ hħ hS, map_smul, twisted_apply ħ hħ hS, odd_mul_self (master_homogeneous ħ hS),
    smul_zero, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero hħ)

theorem antibracket_add (x y z : Full o) :
    antibracket x (y + z) = antibracket x y + antibracket x z := by
  simp only [antibracket, map_add, mul_add, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  abel

theorem antibracket_smul (c : ℂ) (x y : Full o) :
    antibracket x (c • y) = c • antibracket x y := by
  simp only [antibracket, map_smul, mul_smul_comm, Finset.smul_sum, ← smul_add]
  exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

/-- **The map `η` squares to zero**: its derivative at `S` in the direction
`η(S)` vanishes. -/
theorem master_square (hS : Homogeneous (withAnti o) 0 S) :
    ħ • laplacian o (master ħ S) + antibracket S (master ħ S) = 0 := by
  rcases eq_or_ne ħ 0 with rfl | hħ
  · have h₁ := master_square_ne 1 one_ne_zero hS
    have h₂ := master_square_ne (-1) (by norm_num) hS
    simp only [master, map_add, map_smul, antibracket_add, antibracket_smul, laplacian_sq,
      smul_zero, zero_add, one_smul] at h₁ h₂
    simp only [master, zero_smul, zero_add, antibracket_smul]
    linear_combination (norm := module) (2 : ℂ)⁻¹ • h₁ + (2 : ℂ)⁻¹ • h₂
  · exact master_square_ne ħ hħ hS

end HTProof.Point
end
