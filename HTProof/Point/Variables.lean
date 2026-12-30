module

public import HTProof.Fields.KoszulSigns
public import HTProof.Fields.OperatorDerivations

/-!
# Polynomials in even and odd variables

The case `H = T = 0`. Without holomorphic directions a field has no
derivatives, and the local operators `Alg odd 0` are the polynomials in finitely many even and odd
variables. This file defines the variables `var i` and the left derivatives `pd i`. The derivatives
commute up to the sign of the product of their parities (`pd_comm`). A substitution of polynomials
of the right parities for the variables satisfies the chain rule (`pd_subst`). A renaming of the
variables is a special case (`rename`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Point

open Pairing.Koszul (negOne_sq)
open Pairing.Operator
open scoped Classical

variable {ι : Type} (odd : ι → Bool)

/-- The polynomials in the variables indexed by `ι`, which are even or odd. -/
abbrev Poly := Alg odd 0

/-- The parity of the variable `i` as a number. -/
abbrev par (i : ι) : ℕ := (odd i).toNat

/-- The parities of the even variables `x^a`, with index `Sum.inl a`, and of the odd variables
`θ^b`, with index `Sum.inr b`. -/
abbrev split (α β : Type) : α ⊕ β → Bool := Sum.elim (fun _ => false) fun _ => true

/-- The variable with index `i`. -/
def var (i : ι) : Poly odd := jet odd i 0

theorem jet_eq (i : ι) (p : Fin 0 → ℕ) : jet odd i p = var odd i :=
  congrArg (jet odd i) (Subsingleton.elim p 0)

theorem homogeneous_var (i : ι) : Homogeneous odd (par odd i) (var odd i) :=
  homogeneous_jet odd i 0

theorem homogeneous_one : Homogeneous odd 0 (1 : Poly odd) := by
  simpa using homogeneous_scalar odd (H := 0) 1

variable {odd}

/-- An additive statement holds for all polynomials if it holds for the scalars and passes from a
homogeneous polynomial to its product with a variable on the left. -/
theorem poly_induction {P : Poly odd → Prop} (scalar : ∀ z : ℂ, P (algebraMap ℂ _ z))
    (cons : ∀ i k x, Homogeneous odd k x → P x → P (var odd i * x))
    (add : ∀ x y, P x → P y → P (x + y)) (x : Poly odd) : P x := by
  have key (L : List (Jet ι 0)) (z : ℂ) : P (jetProduct odd L * algebraMap ℂ _ z) := by
    induction L with
    | nil => rw [jetProduct_nil, one_mul]; exact scalar z
    | cons a L ih =>
      rw [jetProduct_cons, jet_eq, mul_assoc]
      exact cons _ _ _ ((homogeneous_jetProduct odd L).mul (homogeneous_scalar odd z)) ih
  have h : ∀ z : ℂ, P (x * algebraMap ℂ _ z) := by
    induction x using jetProduct_induction with
    | hL L => exact key L
    | ha x y hx hy => exact fun z => by rw [add_mul]; exact add _ _ (hx z) (hy z)
    | hs c x hx =>
      intro z
      rw [Algebra.smul_def, Algebra.commutes, mul_assoc, ← map_mul]
      exact hx (c * z)
  simpa using h 1

variable (odd)

/-- The left derivative with respect to the variable `i`. -/
def pd (i : ι) : Poly odd →ₗ[ℂ] Poly odd := Pairing.Operator.partialJet odd i 0

theorem pd_var (i j : ι) : pd odd i (var odd j) = if j = i then 1 else 0 :=
  (partialJet_jet odd i j 0 0).trans (by simp)

theorem pd_scalar (i : ι) (z : ℂ) : pd odd i (algebraMap ℂ _ z) = 0 :=
  partialJet_scalar _ _ _ _

theorem pd_one (i : ι) : pd odd i 1 = 0 := by
  simpa using pd_scalar odd i 1

/-- The graded Leibniz rule. -/
theorem pd_mul (i : ι) (x y : Poly odd) :
    pd odd i (x * y) = pd odd i x * y + twist odd (par odd i) x * pd odd i y :=
  partialJet_mul _ _ _ _ _

variable {odd}

theorem pd_mul_homogeneous (i : ι) {k : ℕ} {x : Poly odd} (hx : Homogeneous odd k x)
    (y : Poly odd) : pd odd i (x * y) =
      pd odd i x * y + (-1 : ℂ) ^ (par odd i * k) • (x * pd odd i y) := by
  rw [pd_mul, twist_homogeneous _ hx, smul_mul_assoc]

theorem pd_homogeneous (i : ι) {k : ℕ} {x : Poly odd} (hx : Homogeneous odd k x) :
    Homogeneous odd (k + par odd i) (pd odd i x) :=
  derivation_homogeneous _ _ _ _ hx

/-- A parity twist passes a derivative with the sign of the parities. -/
theorem twist_pd (k : ℕ) (i : ι) (x : Poly odd) :
    twist odd k (pd odd i x) = (-1 : ℂ) ^ (k * par odd i) • pd odd i (twist odd k x) := by
  induction k with
  | zero => rw [twist_zero, twist_zero, zero_mul, pow_zero, one_smul]
  | succ k ih =>
    rw [twist_succ, twist_succ, ih, map_smul, pd, Pairing.Operator.partialJet, reflect_derivation,
      smul_smul, ← pow_add, Nat.succ_mul]

theorem twist_twist (k l : ℕ) (x : Poly odd) :
    twist odd k (twist odd l x) = twist odd (k + l) x := by
  rw [twist, twist, twist, pow_add]
  rfl

variable (odd)

theorem pd_cons (i j : ι) (x : Poly odd) : pd odd i (var odd j * x) =
    (if j = i then x else 0) + (-1 : ℂ) ^ (par odd i * par odd j) • (var odd j * pd odd i x) := by
  rw [pd_mul_homogeneous i (homogeneous_var odd j), pd_var, ite_mul, one_mul, zero_mul]

/-- The derivatives commute up to the sign of the product of their parities. -/
theorem pd_comm (i j : ι) (x : Poly odd) :
    pd odd i (pd odd j x) = (-1 : ℂ) ^ (par odd i * par odd j) • pd odd j (pd odd i x) := by
  induction x using poly_induction with
  | scalar z => rw [pd_scalar, pd_scalar, map_zero, map_zero, smul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
  | cons a k x _ ih =>
    simp only [pd_cons, map_add, map_smul, ih, smul_add, smul_smul, mul_smul_comm]
    have h₁ : pd odd i (if a = j then x else 0) = ((-1 : ℂ) ^ (par odd i * par odd j) *
        (-1) ^ (par odd i * par odd a)) • (if a = j then pd odd i x else 0) := by
      split
      · rename_i h; subst h; rw [negOne_sq, one_smul]
      · rw [map_zero, smul_zero]
    have h₂ : (-1 : ℂ) ^ (par odd j * par odd a) • (if a = i then pd odd j x else 0) =
        (-1 : ℂ) ^ (par odd i * par odd j) • pd odd j (if a = i then x else 0) := by
      split
      · rename_i h; subst h; rw [mul_comm]
      · rw [map_zero, smul_zero, smul_zero]
    rw [h₁, h₂, ← add_assoc, ← add_assoc, add_comm (_ • ite _ _ _)]
    congr 2
    ring

variable {odd} {ν : Type} {odd' : ν → Bool}

/-- Substitute polynomials of the right parities for the variables. -/
def subst (X : ι → Poly odd') (hX : ∀ i, Homogeneous odd' (par odd i) (X i)) :
    Poly odd →ₐ[ℂ] Poly odd' :=
  lift odd (fun i _ => X i) fun i j _ _ => by
    rw [homogeneous_commute (hX i) (hX j), exchange_eq]

variable (X : ι → Poly odd') (hX : ∀ i, Homogeneous odd' (par odd i) (X i))

theorem subst_var (i : ι) : subst X hX (var odd i) = X i := lift_jet _ _ _ _ _

theorem subst_homogeneous {k : ℕ} {x : Poly odd} (hx : Homogeneous odd k x) :
    Homogeneous odd' k (subst X hX x) := by
  have h : reflectFields odd' 0 (subst X hX x) = subst X hX (reflectFields odd 0 x) := by
    clear hx
    induction x using poly_induction with
    | scalar z => simp only [AlgHom.commutes]
    | add x y hx hy => simp only [map_add, hx, hy]
    | cons i k x _ ih =>
      rw [map_mul, map_mul, map_mul, ih, subst_var, hX i, homogeneous_var odd i, map_mul,
        map_smul, subst_var]
  rw [Homogeneous, h, hx, map_smul]

/-- **The chain rule.** -/
theorem pd_subst [Fintype ι] (j : ν) (x : Poly odd) :
    pd odd' j (subst X hX x) = ∑ i, pd odd' j (X i) * subst X hX (pd odd i x) := by
  induction x using poly_induction with
  | scalar z => simp only [AlgHom.commutes, pd_scalar, map_zero, mul_zero, Finset.sum_const_zero]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]
  | cons a k x _ ih =>
    have h (i : ι) : pd odd' j (X i) * subst X hX (pd odd i (var odd a * x)) =
        (if a = i then pd odd' j (X i) * subst X hX x else 0) +
          (-1 : ℂ) ^ (par odd' j * par odd a) •
            (X a * (pd odd' j (X i) * subst X hX (pd odd i x))) := by
      rw [pd_cons, map_add, map_smul, map_mul, subst_var, mul_add, mul_smul_comm, ← mul_assoc,
        homogeneous_commute (pd_homogeneous j (hX i)) (hX a), smul_mul_assoc, smul_smul, mul_assoc]
      congr 1
      · split <;> simp
      · congr 1
        rw [← pow_add, show par odd i * par odd a + (par odd i + par odd' j) * par odd a =
          2 * (par odd i * par odd a) + par odd' j * par odd a by ring, pow_add, pow_mul]
        simp
    rw [map_mul, subst_var, pd_mul_homogeneous j (hX a), ih, Finset.sum_congr rfl fun i _ => h i,
      Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.smul_sum, ← Finset.mul_sum]
    simp

/-- Two algebra maps which agree on the variables are equal. -/
theorem algHom_ext {A : Type*} [Ring A] [Algebra ℂ A] {f g : Poly odd →ₐ[ℂ] A}
    (h : ∀ i, f (var odd i) = g (var odd i)) (x : Poly odd) : f x = g x := by
  induction x using poly_induction with
  | scalar z => rw [AlgHom.commutes, AlgHom.commutes]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | cons i k x _ ih => rw [map_mul, map_mul, h, ih]

section Rename

variable (f : ι → ν) (hf : ∀ i, odd' (f i) = odd i)

/-- Rename the variables, preserving their parities. -/
def rename : Poly odd →ₐ[ℂ] Poly odd' :=
  subst (fun i => var odd' (f i)) fun i => by
    have h := homogeneous_var odd' (f i)
    rwa [par, hf i] at h

theorem rename_var (i : ι) : rename f hf (var odd i) = var odd' (f i) := subst_var _ _ _

theorem rename_homogeneous {k : ℕ} {x : Poly odd} (hx : Homogeneous odd k x) :
    Homogeneous odd' k (rename f hf x) := subst_homogeneous _ _ hx

theorem pd_rename [Fintype ι] (hi : Function.Injective f) (i : ι) (x : Poly odd) :
    pd odd' (f i) (rename f hf x) = rename f hf (pd odd i x) := by
  rw [rename, pd_subst, Finset.sum_eq_single i]
  · rw [pd_var, ite_eq_left rfl, one_mul]
  · intro j _ hj
    rw [pd_var, ite_eq_right fun h => hj (hi h), zero_mul]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem pd_rename_of_notMem [Fintype ι] {j : ν} (hj : j ∉ Set.range f) (x : Poly odd) :
    pd odd' j (rename f hf x) = 0 := by
  rw [rename, pd_subst]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [pd_var, ite_eq_right fun h => hj ⟨i, h⟩, zero_mul]

end Rename

end HTProof.Point
end
