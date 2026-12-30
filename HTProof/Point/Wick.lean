module

public import HTProof.Point.Gauge
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Contractions and Gaussian integrals

The case `H = T = 0`. A kernel is a matrix `K` indexed by the variables. The
contraction `∂_K = ½ ∑ K i j ∂_j ∂_i` removes a pair of variables with the factor `K i j`. The
operator of Batalin and Vilkovisky contracts each field with its antifield (`laplacian_contract`).

Let `P` be even and graded symmetric. The operators `var c + ∑ b, P c b ∂_b` commute up to the same
signs as the variables, so they can be substituted for the variables of a polynomial `x`. The
result, applied to `1`, is the sum `wick P x` over all Wick contractions: the first variable is
contracted with another one or not (`wick_cons`). The contractions with a sum of kernels are
successive contractions (`wick_add`), and `wick P` is the operator `e^(∂_P)` (`wick_exp`).

Let `s` be a quadratic form and `J` an integral with the weight `e^(s/ħ)`, that is, a linear map
which vanishes on the total derivatives (`KillsDerivatives`). Then `J x` is the constant term of
`e^(ħ ∂_P) x` times `J 1`, where `P` is minus the inverse matrix of `s` (`KillsDerivatives.wick`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Point

open Pairing.Koszul (negOne_sq)
open Pairing.Operator
open scoped Classical

variable {ι : Type} [Fintype ι] (odd : ι → Bool)

/-- The contraction `∂_K = ½ ∑ K i j ∂_j ∂_i` with the kernel `K`. It removes a pair of variables
`φ_i φ_j`, moved to the front in this order, with the factor `K i j`. -/
def contract (K : ι → ι → ℂ) : Poly odd →ₗ[ℂ] Poly odd :=
  (2 : ℂ)⁻¹ • ∑ i, ∑ j, K i j • pd odd j ∘ₗ pd odd i

theorem contract_apply (K : ι → ι → ℂ) (x : Poly odd) : contract odd K x =
    (2 : ℂ)⁻¹ • ∑ i, ∑ j, K i j • pd odd j (pd odd i x) := by
  simp [contract]

/-- The kernel which pairs each field with its antifield. -/
def darboux {κ : Type} (o : κ → Bool) : κ ⊕ κ → κ ⊕ κ → ℂ
  | .inl a, .inr b => if a = b then (-1) ^ par o a else 0
  | .inr a, .inl b => if a = b then (-1) ^ par o a else 0
  | _, _ => 0

/-- The operator of Batalin and Vilkovisky contracts each field with its antifield. -/
theorem laplacian_contract {κ : Type} [Fintype κ] (o : κ → Bool) :
    contract (withAnti o) (darboux o) = laplacian o := by
  ext x
  have h (a : κ) : pd (withAnti o) (.inr a) (pd (withAnti o) (.inl a) x) =
      pd (withAnti o) (.inl a) (pd (withAnti o) (.inr a) x) := by
    rw [pd_comm _ (Sum.inl a), par_mul_anti, pow_zero, one_smul]
  simp [contract_apply, laplacian_apply, darboux, h, ← two_smul ℂ, smul_smul]

/-- The even kernels which are graded symmetric: `P i j` vanishes if the parities of `i` and `j`
differ, and `P i j = (-1)^(|i||j|) P j i`. -/
def evenKernels : Submodule ℂ (ι → ι → ℂ) where
  carrier := {P | ∀ i j, (P i j ≠ 0 → odd i = odd j) ∧ P i j = exchange odd i j * P j i}
  zero_mem' i j := by simp
  add_mem' {P P'} h h' i j := by
    refine ⟨fun hn => ?_, by simp only [Pi.add_apply, mul_add, ← (h i j).2, ← (h' i j).2]⟩
    by_contra hij
    exact hn (by simp [not_not.mp (mt (h i j).1 hij), not_not.mp (mt (h' i j).1 hij)])
  smul_mem' c P h i j := ⟨fun hn => (h i j).1 (right_ne_zero_of_mul hn), by
    simp only [Pi.smul_apply, mul_smul_comm, ← (h i j).2]⟩

variable {odd} (P P' : evenKernels odd)

omit [Fintype ι] in
theorem kernel_symm (i j : ι) : P.1 i j = (-1) ^ (par odd i * par odd j) * P.1 j i := by
  rw [(P.2 i j).2, exchange_eq]

omit [Fintype ι] in
/-- An even kernel does not distinguish the signs of its two variables. -/
theorem kernel_sign (i j : ι) (k : ℕ) (x : Poly odd) :
    P.1 i j • (-1 : ℂ) ^ (par odd j * k) • x = (-1 : ℂ) ^ (par odd i * k) • P.1 i j • x := by
  by_cases h : P.1 i j = 0
  · rw [h, zero_smul, zero_smul, smul_zero]
  · rw [par, par, (P.2 i j).1 h, smul_comm]

/-- The contraction of the variable `c` with the other variables, `∑ b, P c b ∂_b`. -/
def leg (c : ι) : Poly odd →ₗ[ℂ] Poly odd := ∑ b, P.1 c b • pd odd b

theorem leg_apply (c : ι) (x : Poly odd) : leg P c x = ∑ b, P.1 c b • pd odd b x := by
  simp [leg]

theorem leg_cons (c d : ι) (x : Poly odd) : leg P c (var odd d * x) =
    P.1 c d • x + (-1 : ℂ) ^ (par odd c * par odd d) • (var odd d * leg P c x) := by
  simp only [leg_apply, pd_cons, smul_add, kernel_sign, Finset.sum_add_distrib, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]

theorem pd_leg (i c : ι) (x : Poly odd) : pd odd i (leg P c x) =
    (-1 : ℂ) ^ (par odd i * par odd c) • leg P c (pd odd i x) := by
  simp only [leg_apply, map_sum, map_smul, pd_comm odd i, mul_comm (par odd i), kernel_sign,
    Finset.smul_sum]

theorem leg_comm (c d : ι) (x : Poly odd) : leg P c (leg P d x) =
    (-1 : ℂ) ^ (par odd c * par odd d) • leg P d (leg P c x) := by
  simp only [leg_apply P c, pd_leg, kernel_sign, map_sum, map_smul, Finset.smul_sum]

/-- The algebra map from the polynomials to the linear operators which sends the variable `c` to
`var c + ∑ b, P c b ∂_b`. These operators commute up to the same signs as the variables. -/
def wickMap : Poly odd →ₐ[ℂ] Module.End ℂ (Poly odd) :=
  lift odd (fun c _ => LinearMap.mulLeft ℂ (var odd c) + leg P c) fun c d _ _ => by
    ext x
    change var odd c * (var odd d * x + leg P d x) + leg P c (var odd d * x + leg P d x) =
      exchange odd c d •
        (var odd d * (var odd c * x + leg P c x) + leg P d (var odd c * x + leg P c x))
    have h : var odd c * (var odd d * x) = exchange odd c d • (var odd d * (var odd c * x)) := by
      rw [← mul_assoc, var, var, commute, smul_mul_assoc, mul_assoc]
    rw [map_add, map_add, leg_cons, leg_cons, leg_comm P c d, kernel_symm P c d, mul_add, mul_add,
      h, exchange_eq, mul_comm (par odd d), mul_smul]
    simp only [smul_add, smul_smul, negOne_sq, one_smul]
    abel

/-- The sum over all Wick contractions with the even kernel `P`, that is, the operator `e^(∂_P)`
(`wick_exp`). -/
def wick : Poly odd →ₗ[ℂ] Poly odd := LinearMap.applyₗ 1 ∘ₗ (wickMap P).toLinearMap

theorem wick_scalar (z : ℂ) : wick P (algebraMap ℂ _ z) = algebraMap ℂ _ z := by
  change wickMap P (algebraMap ℂ _ z) 1 = _
  rw [AlgHom.commutes, Module.algebraMap_end_apply, Algebra.algebraMap_eq_smul_one]

theorem wick_one : wick P 1 = 1 := by
  simpa using wick_scalar P 1

/-- The first variable is either contracted or not. -/
theorem wick_cons (c : ι) (x : Poly odd) :
    wick P (var odd c * x) = var odd c * wick P x + leg P c (wick P x) := by
  change wickMap P (var odd c * x) 1 = _
  rw [map_mul, Module.End.mul_apply, wickMap, var, lift_jet]
  rfl

/-- Wick contractions commute with the derivatives. -/
theorem pd_wick (i : ι) (x : Poly odd) : pd odd i (wick P x) = wick P (pd odd i x) := by
  induction x using poly_induction with
  | scalar z => rw [wick_scalar, pd_scalar, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | cons c k x _ ih =>
    rw [wick_cons, map_add, pd_cons, pd_leg, ih, pd_cons, map_add, map_smul, wick_cons, smul_add]
    split
    · exact add_assoc _ _ _
    · rw [map_zero, add_assoc]

theorem leg_add (c : ι) (x : Poly odd) : leg (P + P') c x = leg P c x + leg P' c x := by
  simp only [leg_apply, ← Finset.sum_add_distrib, ← add_smul]
  rfl

theorem leg_smul (z : ℂ) (c : ι) (x : Poly odd) : leg (z • P) c x = z • leg P c x := by
  simp only [leg_apply, Finset.smul_sum, smul_smul]
  rfl

theorem wick_leg (c : ι) (x : Poly odd) : wick P (leg P' c x) = leg P' c (wick P x) := by
  simp only [leg_apply, map_sum, map_smul, pd_wick]

/-- The contractions with a sum of kernels are successive contractions. -/
theorem wick_add : wick (P + P') = wick P ∘ₗ wick P' := by
  ext x
  induction x using poly_induction with
  | scalar z => simp only [LinearMap.comp_apply, wick_scalar]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | cons c k x _ ih =>
    rw [LinearMap.comp_apply] at ih ⊢
    rw [wick_cons, ih, leg_add, wick_cons, map_add, wick_cons, wick_leg, add_assoc]

theorem wick_zero : wick (0 : evenKernels odd) = LinearMap.id := by
  ext x
  induction x using poly_induction with
  | scalar z => exact wick_scalar _ z
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | cons c k x _ ih => simp [wick_cons, ih, leg_apply]

theorem twist_wick (k : ℕ) (x : Poly odd) : twist odd k (wick P x) = wick P (twist odd k x) := by
  induction x using poly_induction with
  | scalar z => simp only [wick_scalar, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]
  | cons c l x _ ih =>
    have h (y : Poly odd) : twist odd k (leg P c y) =
        (-1 : ℂ) ^ (par odd c * k) • leg P c (twist odd k y) := by
      simp only [leg_apply, map_sum, map_smul, twist_pd, mul_comm k, kernel_sign, Finset.smul_sum]
    rw [wick_cons, map_add, h, map_mul, map_mul, ih, twist_homogeneous k (homogeneous_var odd c),
      mul_comm k, smul_mul_assoc, smul_mul_assoc, map_smul, wick_cons, smul_add]

theorem contract_eq_leg (x : Poly odd) :
    contract odd P.1 x = (2 : ℂ)⁻¹ • ∑ i, leg P i (pd odd i x) := by
  simp only [contract_apply, leg_apply]

theorem contract_cons (c : ι) (x : Poly odd) :
    contract odd P.1 (var odd c * x) = var odd c * contract odd P.1 x + leg P c x := by
  have h (i : ι) : leg P i (pd odd i (var odd c * x)) = (if c = i then leg P i x else 0) +
      (P.1 c i • pd odd i x + var odd c * leg P i (pd odd i x)) := by
    rw [pd_cons, map_add, map_smul, leg_cons, kernel_symm P i c, mul_smul, smul_add]
    simp only [smul_smul, ← mul_assoc, negOne_sq, one_mul, one_smul]
    split <;> simp
  rw [contract_eq_leg, contract_eq_leg, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ c), ← leg_apply,
    ← Finset.mul_sum, mul_smul_comm]
  module

theorem pd_contract (k : ι) (x : Poly odd) :
    pd odd k (contract odd P.1 x) = contract odd P.1 (pd odd k x) := by
  simp only [contract_eq_leg, map_smul, map_sum, pd_leg, pd_comm odd k, smul_smul, negOne_sq,
    one_smul]

/-- **The Wick contractions are the exponential of the operator `∂_P`**, whose powers vanish on
each polynomial from some power on. -/
theorem wick_exp (x : Poly odd) : ∃ N : ℕ, ∀ M ≥ N, (contract odd P.1 ^ M) x = 0 ∧
    wick P x = ∑ n ∈ Finset.range M, (n.factorial : ℂ)⁻¹ • (contract odd P.1 ^ n) x := by
  have e (n : ℕ) (y : Poly odd) :
      (contract odd P.1 ^ (n + 1)) y = (contract odd P.1 ^ n) (contract odd P.1 y) := by
    rw [pow_succ, Module.End.mul_apply]
  induction x using poly_induction with
  | scalar z =>
    have h (n : ℕ) : (contract odd P.1 ^ (n + 1)) (algebraMap ℂ _ z) = 0 := by
      simp [e, contract_apply, pd_scalar]
    refine ⟨1, fun M hM => ?_⟩
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hM
    simp [wick_scalar, Finset.sum_range_succ', h]
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    refine ⟨max N N', fun M hM => ?_⟩
    have h₁ := hN M (le_of_max_le_left hM)
    have h₂ := hN' M (le_of_max_le_right hM)
    simp only [map_add, h₁.1, h₂.1, h₁.2, h₂.2, smul_add, Finset.sum_add_distrib, add_zero,
      true_and]
  | cons c k x _ ih =>
    have hl (n : ℕ) (y : Poly odd) : (contract odd P.1 ^ n) (leg P c y) =
        leg P c ((contract odd P.1 ^ n) y) :=
      LinearMap.congr_fun ((show Commute (contract odd P.1 : Module.End ℂ (Poly odd)) (leg P c)
        from LinearMap.ext fun y => by simp [leg_apply, pd_contract]).pow_left n) y
    have hc (n : ℕ) (y : Poly odd) : (contract odd P.1 ^ (n + 1)) (var odd c * y) =
        var odd c * (contract odd P.1 ^ (n + 1)) y +
          ((n + 1 : ℕ) : ℂ) • leg P c ((contract odd P.1 ^ n) y) := by
      induction n generalizing y with
      | zero => simp [contract_cons]
      | succ n ih =>
        rw [e, contract_cons, map_add, ih, hl, e (n + 1), e n y]
        push_cast
        module
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun M hM => ?_⟩
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hM)
    have h₁ := hN M (Nat.le_of_succ_le_succ hM)
    have h₂ := hN (M + 1) (Nat.le_of_succ_le hM)
    have hf (n : ℕ) : ((n + 1).factorial : ℂ)⁻¹ * (n + 1 : ℕ) = (n.factorial : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev,
        inv_mul_cancel_right₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero)]
    refine ⟨by rw [hc, h₁.1, h₂.1]; simp, ?_⟩
    rw [wick_cons, Finset.sum_range_succ']
    nth_rw 1 [h₂.2]
    rw [h₁.2, Finset.sum_range_succ']
    simp only [hc, smul_add, smul_smul, hf, Finset.sum_add_distrib, mul_add, Finset.mul_sum,
      mul_smul_comm, map_sum, map_smul, pow_zero, Module.End.one_apply]
    abel

/-- The quadratic form `½ ∑ A a b φ_a φ_b`. -/
def quadratic (A : evenKernels odd) : Poly odd :=
  (2 : ℂ)⁻¹ • ∑ a, ∑ b, A.1 a b • (var odd a * var odd b)

theorem pd_quadratic (A : evenKernels odd) (c : ι) :
    pd odd c (quadratic A) = ∑ b, A.1 c b • var odd b := by
  have h : quadratic A = (2 : ℂ)⁻¹ • ∑ a, var odd a * ∑ b, A.1 a b • var odd b := by
    simp only [quadratic, Finset.mul_sum, mul_smul_comm]
  rw [h]
  simp only [map_smul, map_sum, pd_cons, pd_var, smul_ite, smul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_smul_comm, mul_one, smul_smul,
    ← kernel_symm]
  module

/-- Minus the inverse of an even graded symmetric matrix is again even and graded symmetric. So the
propagator of `KillsDerivatives.wick` needs no assumption. -/
theorem neg_inverse_mem {ι : Type} [Fintype ι] {odd : ι → Bool} (A : evenKernels odd)
    (B : ι → ι → ℂ) (hB : ∀ a c, ∑ b, B a b * A.1 b c = if a = c then -1 else 0) :
    B ∈ evenKernels odd := by
  -- the sign matrix `D`
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i => (-1 : ℂ) ^ par odd i
  let M : Matrix ι ι ℂ := Matrix.of A.1
  let N : Matrix ι ι ℂ := Matrix.of B
  have hDD : D * D = 1 := by simp [D, negOne_sq]
  have hNM : N * M = -1 := by
    ext a c
    rw [Matrix.mul_apply]
    refine (hB a c).trans ?_
    by_cases h : a = c <;> simp [h]
  have hMN : M * N = -1 := by
    have h : (-N) * M = 1 := by rw [Matrix.neg_mul, hNM, neg_neg]
    have := mul_eq_one_comm.mp h
    rw [Matrix.mul_neg] at this
    rw [← this, neg_neg]
  -- `A` commutes with `D`, and its transpose is `D A`
  have hs (i j : ι) (h : A.1 i j ≠ 0) : (-1 : ℂ) ^ par odd i = (-1) ^ par odd j := by
    rw [par, par, (A.2 i j).1 h]
  have hc : D * M = M * D := by
    ext i j
    simp only [D, M, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    by_cases h : A.1 i j = 0
    · rw [h, mul_zero, zero_mul]
    · rw [hs i j h, mul_comm]
  have ht : M.transpose = D * M := by
    ext i j
    simp only [D, M, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.of_apply]
    rw [(A.2 j i).2, exchange_eq]
    by_cases h : A.1 i j = 0
    · rw [h, mul_zero, mul_zero]
    · change _ = (-1 : ℂ) ^ (odd i).toNat * _
      rw [(A.2 i j).1 h]
      cases odd j <;> simp
  have hcN : D * N = N * D := by
    have h1 : N * (D * M) * N = N * (M * D) * N := by rw [hc]
    have h2 : N * (D * M) * N = -(N * D) := by
      rw [← mul_assoc, mul_assoc (N * D), hMN, mul_neg, mul_one]
    have h3 : N * (M * D) * N = -(D * N) := by
      rw [← mul_assoc, hNM, neg_mul, one_mul, neg_mul]
    rw [h2, h3] at h1
    exact (neg_injective h1).symm
  have htN : N.transpose = D * N := by
    have h1 : (M * N).transpose = -1 := by rw [hMN]; simp
    rw [Matrix.transpose_mul, ht] at h1
    have h2 : N.transpose * (D * M) * N = -N := by rw [h1, neg_mul, one_mul]
    have h3 : N.transpose * (D * M) * N = -(N.transpose * D) := by
      rw [← mul_assoc, mul_assoc (N.transpose * D), hMN, mul_neg, mul_one]
    have h4 : N.transpose * D = N := neg_injective (h3.symm.trans h2)
    calc N.transpose = N.transpose * (D * D) := by rw [hDD, mul_one]
      _ = N * D := by rw [← mul_assoc, h4]
      _ = D * N := hcN.symm
  intro i j
  have e1 : (-1 : ℂ) ^ par odd i * B i j = B i j * (-1) ^ par odd j := by
    have := congrFun (congrFun hcN i) j
    simpa [D, N, Matrix.diagonal_mul, Matrix.mul_diagonal] using this
  have hp : B i j ≠ 0 → odd i = odd j := by
    intro h
    have e : (-1 : ℂ) ^ (odd i).toNat = (-1) ^ (odd j).toNat :=
      mul_right_cancel₀ h (e1.trans (mul_comm _ _))
    revert e
    cases odd i <;> cases odd j <;> norm_num
  refine ⟨hp, ?_⟩
  have e2 : B j i = (-1 : ℂ) ^ par odd i * B i j := by
    have := congrFun (congrFun htN i) j
    simpa [D, N, Matrix.diagonal_mul] using this
  rw [e2, exchange_eq]
  by_cases h : B i j = 0
  · rw [h, mul_zero, mul_zero]
  · change _ = _ * ((-1 : ℂ) ^ (odd i).toNat * _)
    rw [← hp h]
    cases odd i <;> simp

/-- **A Gaussian integral is the sum over the Wick contractions with the propagator**
`P = -A⁻¹`. If `J` is an integral with the weight `e^(s/ħ)`, where `s = ½ ∑ A a b φ_a φ_b`, then
`J x` is the constant term of `e^(ħ ∂_P) x` times `J 1`. -/
theorem KillsDerivatives.wick [DecidableEq ι] {M : Type*} [AddCommGroup M] [Module ℂ M] {ħ : ℂ}
    (hħ : ħ ≠ 0) {A P : evenKernels odd}
    (hP : ∀ a c, ∑ b, P.1 a b * A.1 b c = if a = c then -1 else 0)
    {J : Poly odd →ₗ[ℂ] M} (hJ : KillsDerivatives ħ (quadratic A) J) (x : Poly odd) :
    J x = constant odd 0 (Point.wick (ħ • P) x) • J 1 := by
  have h₁ (c : ι) (y : Poly odd) : J (var odd c * y) = ħ • J (leg P c y) := by
    have h : ∑ a, P.1 c a • ∑ b, A.1 a b • var odd b = -var odd c := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp [← Finset.sum_smul, hP]
    have h' : J (∑ a, P.1 c a • cov ħ (quadratic A) a y) = 0 := by
      simp only [map_sum, map_smul, hJ _ _, smul_zero, Finset.sum_const_zero]
    simp only [cov_apply, pd_quadratic, smul_add, Finset.sum_add_distrib, smul_comm _ ħ⁻¹,
      ← Finset.smul_sum, ← smul_mul_assoc, ← Finset.sum_mul, h, ← leg_apply] at h'
    rw [smul_mul_assoc, neg_mul, smul_neg, map_add, map_neg, map_smul, add_neg_eq_zero] at h'
    rw [h', smul_inv_smul₀ hħ]
  have h₂ (y : Poly odd) : J (Point.wick (-ħ • P) y) = constant odd 0 y • J 1 := by
    induction y using poly_induction with
    | scalar z =>
      rw [wick_scalar, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_smul]
    | cons c k x _ _ =>
      rw [wick_cons, map_add, h₁, leg_smul, map_smul, neg_smul, add_neg_cancel, map_mul, var,
        constant_jet, zero_mul, zero_smul]
  have h₃ := LinearMap.congr_fun (wick_add (-ħ • P) (ħ • P)) x
  rw [← add_smul, neg_add_cancel, zero_smul, wick_zero] at h₃
  exact (congrArg J h₃).trans (h₂ _)

end HTProof.Point
end
