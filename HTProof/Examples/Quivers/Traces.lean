module

public import HTProof.Examples.HolomorphicGaugeExact
public import HTProof.Examples.UniformCotangent
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# The gauge algebra of a quiver and its trace forms

Algebra for the examples of section 8 of `SPEC.md`. A quiver has **gauge nodes** `γ ∈ Γ`, **flavour nodes** `f ∈ F` and
arrows `i ∈ μ` between nodes. For each node `c` let `K c` be a finite set. The gauge algebra is the product of the Lie
algebras of the matrices with rows and columns in `K γ`, for the gauge nodes `γ` (`Gauge`). To an arrow `i` from `c` to
`d` belongs a matrix field `X_i` with rows in `K c` and columns in `K d` (`Fields`). An element `x` of the gauge algebra
acts by `X_i ↦ x_c X_i - X_i x_d`, where `x_f = 0` for the flavour nodes (`node`).

* `trace_power`: the trace of the `m`-th power of this action is the sum over the arrows `i` from `c` to `d` and over
  `k ≤ m` of `(-1)^(m-k) binom(m, k) tr x_c^k tr x_d^(m-k)`. Here `tr 1` is the number of elements of `K c`.
* `trace_adjoint`: the adjoint representation is the case with one loop at each gauge node.
* `trace_iff`: the traces of the `m`-th powers on the matter fields and on the gauge algebra are the same for all finite
  sets `K c` if and only if `E(γ, c) + (-1)^m E(c, γ) = 0` for all gauge nodes `γ` and all nodes `c` (`Balanced`). Here
  `E(c, d)` is the number of the arrows from `c` to `d`, minus one if `c = d` is a gauge node (`excess`).
* `trace_iff_one`: it is enough to know the traces for the sets with exactly one element for a given flavour node.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Strings
open Strings.Lines (sizes)
open Pairing.Examples.HolomorphicGauge (traceDifference)
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Traces -/

section Traces

/-- The trace of a linear map which acts on each factor of a product. -/
theorem trace_pi {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] (m : ∀ i, Module.Basis (β i) ℂ (M i))
    (T : ∀ i, Module.End ℂ (M i)) : LinearMap.trace ℂ (∀ i, M i)
      (LinearMap.pi fun i => T i ∘ₗ LinearMap.proj i) = ∑ i, LinearMap.trace ℂ (M i) (T i) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basis m), Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_eq_matrix_trace ℂ (m i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Pi.basis_repr,
    Pi.basis_apply]
  change (m i).repr (T i (Pi.single i (m i j) i)) j = _
  rw [Pi.single_eq_same]

variable {K K' : Type*} [Fintype K] [Fintype K'] [DecidableEq K] [DecidableEq K']

theorem units_apply (p : K × K') : Matrix.stdBasis ℂ K K' p = Matrix.single p.1 p.2 1 :=
  Matrix.stdBasis_eq_single ℂ p.1 p.2

/-- The coordinates of a matrix for the basis of the matrix units are its entries. -/
theorem units_repr (x : Matrix K K' ℂ) (p : K × K') : (Matrix.stdBasis ℂ K K').repr x p = x p.1 p.2 := by
  have h := congrArg (fun y : Matrix K K' ℂ => y p.1 p.2) ((Matrix.stdBasis ℂ K K').sum_repr x)
  simp only [Matrix.sum_apply, Matrix.smul_apply, units_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at h
  rw [← h, Finset.sum_eq_single p (fun q _ hq => ite_eq_right fun h' => hq (Prod.ext h'.1 h'.2))
    fun h' => absurd (Finset.mem_univ _) h', ite_eq_left ⟨rfl, rfl⟩]

/-- The linear map `v ↦ X v - v Y` of matrices. -/
def sides (X : Matrix K K ℂ) (Y : Matrix K' K' ℂ) : Module.End ℂ (Matrix K K' ℂ) :=
  mulLeftLinearMap K' ℂ X - mulRightLinearMap K ℂ Y

/-- The trace of `v ↦ X v Y` is the product of the traces of `X` and `Y`. -/
theorem trace_left_right (X : Matrix K K ℂ) (Y : Matrix K' K' ℂ) : LinearMap.trace ℂ (Matrix K K' ℂ)
    (mulLeftLinearMap K' ℂ X * mulRightLinearMap K ℂ Y) = X.trace * Y.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ K K'), Matrix.trace, Matrix.trace, Matrix.trace,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, units_repr, Matrix.stdBasis_eq_single]
  change (X * (Matrix.single i j (1 : ℂ) * Y)) i j = X i i * Y j j
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.single_mul_apply_same, one_mul]
  · intro k _ hk
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hk, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The trace of a power of `v ↦ X v - v Y`.** -/
theorem trace_sides (X : Matrix K K ℂ) (Y : Matrix K' K' ℂ) (m : ℕ) : LinearMap.trace ℂ _ (sides X Y ^ m) =
    ∑ k ∈ Finset.range (m + 1), (-1) ^ (m - k) * m.choose k * ((X ^ k).trace * (Y ^ (m - k)).trace) := by
  let A : Module.End ℂ (Matrix K K' ℂ) := mulLeftLinearMap K' ℂ X
  let B : Module.End ℂ (Matrix K K' ℂ) := mulRightLinearMap K ℂ Y
  have h1 (k : ℕ) : A ^ k = mulLeftLinearMap K' ℂ (X ^ k) := by
    induction k with
    | zero => exact (mulLeftLinearMap_one).symm
    | succ k ih => rw [pow_succ, pow_succ, ih, mulLeftLinearMap_mul]; rfl
  have h2 (k : ℕ) : B ^ k = mulRightLinearMap K ℂ (Y ^ k) := by
    induction k with
    | zero => exact (mulRightLinearMap_one).symm
    | succ k ih => rw [pow_succ, pow_succ', ih, mulRightLinearMap_mul]; rfl
  have h3 : Commute A B := commute_mulLeftLinearMap_mulRightLinearMap X Y
  change LinearMap.trace ℂ _ ((A - B) ^ m) = _
  rw [sub_eq_add_neg, h3.neg_right.add_pow, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h4 : A ^ k * (-B) ^ (m - k) * (m.choose k : Module.End ℂ (Matrix K K' ℂ)) =
      ((-1) ^ (m - k) * m.choose k : ℂ) • (mulLeftLinearMap K' ℂ (X ^ k) * mulRightLinearMap K ℂ (Y ^ (m - k))) := by
    have h5 : (-B) ^ (m - k) = ((-1) ^ (m - k) : ℂ) • B ^ (m - k) := by
      rw [← neg_one_smul ℂ B, smul_pow]
    rw [h5, ← h1, ← h2, mul_smul_comm, smul_mul_assoc, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [h4, map_smul, trace_left_right, smul_eq_mul]

end Traces

/-! ## The gauge algebra and the matter fields -/

variable {Γ F μ : Type} (K : Γ ⊕ F → Type) [∀ c, Fintype (K c)] [∀ c, DecidableEq (K c)] (a : Types μ (Γ ⊕ F))

/-- **The gauge algebra**: a matrix for each gauge node. -/
abbrev Gauge : Type := ∀ γ : Γ, Matrix (K (.inl γ)) (K (.inl γ)) ℂ

/-- **The matter fields**: for each arrow a matrix, whose rows belong to its first node and whose columns belong to its
second node. -/
abbrev Fields : Type := ∀ i : μ, Matrix (K (a.src i)) (K (a.tgt i)) ℂ

variable {K}

/-- The matrix at a node. At a flavour node it is zero. -/
def node (x : Gauge K) : ∀ c, Matrix (K c) (K c) ℂ
  | .inl γ => x γ
  | .inr _ => 0

variable {a}

/-- **The action of the gauge algebra** on the matter fields. -/
@[reducible] def action : LieRingModule (Gauge K) (Fields K a) where
  bracket x v i := node x (a.src i) * v i - v i * node x (a.tgt i)
  add_lie x y v := by
    have h (c) : node (x + y) c = node x c + node y c := by cases c <;> simp [node]
    funext i
    simp only [h, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
    abel
  lie_add x v w := by
    funext i
    simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
    abel
  leibniz_lie x y v := by
    have h (c) : node ⁅x, y⁆ c = node x c * node y c - node y c * node x c := by
      cases c
      · rfl
      · simp [node]
    funext i
    simp only [h, Pi.add_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel

attribute [local instance] action

theorem action_module : LieModule ℂ (Gauge K) (Fields K a) where
  smul_lie z x v := by
    have h (c) : node (z • x) c = z • node x c := by cases c <;> simp [node]
    funext i
    change node (z • x) _ * v i - v i * node (z • x) _ = z • (node x _ * v i - v i * node x _)
    rw [h, h, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  lie_smul z x v := by
    funext i
    change node x _ * (z • v i) - (z • v i) * node x _ = z • (node x _ * v i - v i * node x _)
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

attribute [local instance] action_module

/-! ## The traces of the powers -/

variable [Fintype μ]

/-- **The trace of a power** on the matter fields. -/
theorem trace_power (x : Gauge K) (m : ℕ) :
    LinearMap.trace ℂ (Fields K a) (LieModule.toEnd ℂ (Gauge K) (Fields K a) x ^ m) =
      ∑ i, ∑ k ∈ Finset.range (m + 1), (-1) ^ (m - k) * m.choose k *
        ((node x (a.src i) ^ k).trace * (node x (a.tgt i) ^ (m - k)).trace) := by
  have h : LieModule.toEnd ℂ (Gauge K) (Fields K a) x ^ m =
      LinearMap.pi fun i => (sides (node x (a.src i)) (node x (a.tgt i)) ^ m) ∘ₗ LinearMap.proj i := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', ih]
      refine LinearMap.ext fun v => funext fun i => ?_
      rw [LinearMap.pi_apply, pow_succ']
      rfl
  rw [h, trace_pi fun i => Matrix.stdBasis ℂ (K (a.src i)) (K (a.tgt i))]
  exact Finset.sum_congr rfl fun i _ => trace_sides _ _ m

variable [Fintype Γ]

/-- **The trace of a power in the adjoint representation**: there is one loop at each gauge node. -/
theorem trace_adjoint (x : Gauge K) (m : ℕ) :
    LinearMap.trace ℂ (Gauge K) (LieAlgebra.ad ℂ (Gauge K) x ^ m) =
      ∑ γ, ∑ k ∈ Finset.range (m + 1), (-1) ^ (m - k) * m.choose k * ((x γ ^ k).trace * (x γ ^ (m - k)).trace) :=
  trace_power (K := K) (a := (⟨.inl, .inl⟩ : Types Γ (Γ ⊕ F))) x m

/-! ## The numbers of the arrows -/

section Arrows

variable (a) in
/-- The number of the arrows from `c` to `d`. -/
def arrows (c d : Γ ⊕ F) : ℕ := Nat.card {i // a.src i = c ∧ a.tgt i = d}

variable (a) in
/-- **The excess**: the number of the arrows from `c` to `d`, minus one if `c = d` is a gauge node. The ghosts of a
gauge node count like an arrow with the opposite sign. -/
def excess (c d : Γ ⊕ F) : ℤ := arrows a c d - if c = d ∧ c.isLeft = true then 1 else 0

variable (a) in
/-- The combination `E(c, d) + (-1)^m E(d, c)` of the excesses of two nodes. -/
def balance (m : ℕ) (c d : Γ ⊕ F) : ℤ := excess a c d + (-1) ^ m * excess a d c

variable (a) in
/-- **The condition on the numbers of the arrows** for the traces of the `m`-th powers:
`E(γ, c) + (-1)^m E(c, γ) = 0` for all gauge nodes `γ` and all nodes `c`. -/
def Balanced (m : ℕ) : Prop := ∀ (γ : Γ) (c : Γ ⊕ F), balance a m (.inl γ) c = 0

/-- A sum over the arrows, sorted by the nodes. -/
theorem sum_arrows [Fintype F] {M : Type*} [AddCommGroup M] (T : Γ ⊕ F → Γ ⊕ F → M) :
    ∑ i, T (a.src i) (a.tgt i) = ∑ c, ∑ d, (arrows a c d : ℤ) • T c d := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun i => (a.src i, a.tgt i)) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h (i) (hi : i ∈ Finset.univ.filter fun i => (a.src i, a.tgt i) = x) :
      T (a.src i) (a.tgt i) = T x.1 x.2 := by rw [← (Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, natCast_zsmul, arrows, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Prod.ext_iff]

/-- A sum over the arrows and the gauge nodes, sorted by the nodes. -/
theorem sum_excess [Fintype F] {M : Type*} [AddCommGroup M] (T : Γ ⊕ F → Γ ⊕ F → M) :
    ∑ i, T (a.src i) (a.tgt i) - ∑ γ : Γ, T (.inl γ) (.inl γ) = ∑ c, ∑ d, excess a c d • T c d := by
  have h2 : ∑ γ : Γ, T (.inl γ) (.inl γ) =
      ∑ c : Γ ⊕ F, ∑ d, (if c = d ∧ c.isLeft = true then 1 else 0 : ℤ) • T c d := by
    simp only [ite_smul, one_smul, zero_smul, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Fintype.sum_sum_type, Sum.isLeft_inl, Sum.isLeft_inr, Bool.false_eq_true, ite_false, Finset.sum_const_zero,
      add_zero]
  rw [sum_arrows, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => (sub_smul _ _ _).symm

/-- The contribution of an arrow from `c` to `d` to the trace of the `m`-th power. -/
def pairTrace (x : Gauge K) (m : ℕ) (c d : Γ ⊕ F) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), (-1) ^ (m - k) * m.choose k * ((node x c ^ k).trace * (node x d ^ (m - k)).trace)

omit [Fintype Γ] in
theorem pairTrace_symm (x : Gauge K) (m : ℕ) (c d : Γ ⊕ F) :
    pairTrace x m d c = (-1) ^ m * pairTrace x m c d := by
  rw [pairTrace, ← Finset.sum_range_reflect, pairTrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show m + 1 - 1 - k = m - k by omega, Nat.sub_sub_self hk, Nat.choose_symm hk]
  have h : (-1 : ℂ) ^ k = (-1) ^ m * (-1) ^ (m - k) := by
    rw [← pow_add, show m + (m - k) = k + 2 * (m - k) by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [h]
  ring

omit [Fintype Γ] in
theorem pairTrace_flavour (x : Gauge K) {m : ℕ} (hm : 0 < m) (f f' : F) : pairTrace x m (.inr f) (.inr f') = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  change _ * (((0 : Matrix _ _ ℂ) ^ k).trace * ((0 : Matrix _ _ ℂ) ^ (m - k)).trace) = 0
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [zero_pow (M₀ := Matrix (K (.inr f')) (K (.inr f')) ℂ) (n := m - 0) (by omega), Matrix.trace_zero, mul_zero,
      mul_zero]
  · rw [zero_pow (M₀ := Matrix (K (.inr f)) (K (.inr f)) ℂ) hk.ne', Matrix.trace_zero, zero_mul, mul_zero]

/-- **If the numbers of the arrows are balanced, the traces of the powers are the same.** -/
theorem Balanced.trace_eq [Fintype F] {m : ℕ} (h : Balanced a m) (hm : 0 < m) (x : Gauge K) :
    LinearMap.trace ℂ (Fields K a) (LieModule.toEnd ℂ (Gauge K) (Fields K a) x ^ m) =
      LinearMap.trace ℂ (Gauge K) (LieAlgebra.ad ℂ (Gauge K) x ^ m) := by
  have h (γ : Γ) (c : Γ ⊕ F) : excess a (.inl γ) c + (-1) ^ m * excess a c (.inl γ) = 0 := h γ c
  rw [trace_power, trace_adjoint, ← sub_eq_zero]
  change ∑ i, pairTrace x m (a.src i) (a.tgt i) - ∑ γ, pairTrace x m (.inl γ) (.inl γ) = 0
  rw [sum_excess (pairTrace x m)]
  have h1 (c d : Γ ⊕ F) : ((excess a c d + (-1) ^ m * excess a d c : ℤ) : ℂ) * pairTrace x m c d = 0 := by
    rcases c with γ | f
    · rw [h γ d, Int.cast_zero, zero_mul]
    · rcases d with γ | f'
      · have h2 : excess a (.inr f) (.inl γ) + (-1) ^ m * excess a (.inl γ) (.inr f) =
            (-1) ^ m * (excess a (.inl γ) (.inr f) + (-1) ^ m * excess a (.inr f) (.inl γ)) := by
          rw [mul_add, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, add_comm]
        rw [h2, h γ, mul_zero, Int.cast_zero, zero_mul]
      · rw [pairTrace_flavour x hm, mul_zero]
  have h2 : ∑ c, ∑ d, excess a c d • pairTrace x m c d =
      ∑ c, ∑ d, ((-1) ^ m * excess a d c : ℤ) • pairTrace x m c d := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [pairTrace_symm x m c d, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have h3 : ∑ c, ∑ d, excess a c d • pairTrace x m c d + ∑ c, ∑ d, excess a c d • pairTrace x m c d = 0 := by
    nth_rewrite 2 [h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [← add_smul, zsmul_eq_mul, h1]
  exact add_self_eq_zero.mp h3

/-! ### A test with two indices -/

/-- For diagonal matrices the contribution of an arrow is a sum over pairs of eigenvalues. -/
theorem trace_diagonal {J J' : Type*} [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J'] (l : J → ℂ)
    (l' : J' → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1) ^ (m - k) * m.choose k *
      ((Matrix.diagonal l ^ k).trace * (Matrix.diagonal l' ^ (m - k)).trace) = ∑ p, ∑ q, (l p - l' q) ^ m := by
  have h (p : J) (q : J') : (l p - l' q) ^ m =
      ∑ k ∈ Finset.range (m + 1), (-1) ^ (m - k) * m.choose k * (l p ^ k * l' q ^ (m - k)) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow]
    ring
  simp only [h, Matrix.diagonal_pow, Matrix.trace_diagonal, Pi.pow_apply, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
  simp only [Finset.mul_sum]

variable {I : Type} [Fintype I] {τ : I → Γ ⊕ F}

omit [Fintype Γ] [Fintype I] in
theorem node_diagonal {l : I → ℂ} (hl : ∀ p f, τ p = .inr f → l p = 0) (c : Γ ⊕ F) :
    node (K := Indices τ) (fun _ => Matrix.diagonal fun p => l p.1) c = Matrix.diagonal fun p => l p.1 := by
  rcases c with γ | f
  · rfl
  · rw [show (fun p : Indices τ (.inr f) => l p.1) = fun _ => 0 from funext fun p => hl p.1 f p.2, Matrix.diagonal_zero]
    rfl

omit [Fintype Γ] in
theorem sum_indices_type (c : Γ ⊕ F) (T : I → ℂ) : ∑ p : Indices τ c, T p.1 = ∑ p, if τ p = c then T p else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) T).symm

/-- The difference of the traces for a diagonal matrix. -/
theorem trace_test [Fintype F] {l : I → ℂ} (hl : ∀ p f, τ p = .inr f → l p = 0) (m : ℕ) :
    LinearMap.trace ℂ (Fields (Indices τ) a) (LieModule.toEnd ℂ (Gauge (Indices τ)) (Fields (Indices τ) a)
        (fun _ => Matrix.diagonal fun p => l p.1) ^ m) -
      LinearMap.trace ℂ (Gauge (Indices τ)) (LieAlgebra.ad ℂ (Gauge (Indices τ))
        (fun _ => Matrix.diagonal fun p => l p.1) ^ m) =
          ∑ p, ∑ q, excess a (τ p) (τ q) • (l p - l q) ^ m := by
  let x : Gauge (Indices τ) := fun _ => Matrix.diagonal fun p => l p.1
  have h1 (c d : Γ ⊕ F) : pairTrace x m c d =
      ∑ p, ∑ q, if τ p = c ∧ τ q = d then (l p - l q) ^ m else 0 := by
    unfold pairTrace
    rw [node_diagonal hl c, node_diagonal hl d, trace_diagonal,
      sum_indices_type c fun p => ∑ q : Indices τ d, (l p - l q) ^ m]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_indices_type d fun q => (l p - l q) ^ m]
    split_ifs with h <;> simp [h]
  rw [trace_power, trace_adjoint]
  change ∑ i, pairTrace x m (a.src i) (a.tgt i) - ∑ γ, pairTrace x m (.inl γ) (.inl γ) = _
  rw [sum_excess (pairTrace x m)]
  have h2 (p q : I) : excess a (τ p) (τ q) • (l p - l q) ^ m =
      ∑ c, ∑ d, excess a c d • if τ p = c ∧ τ q = d then (l p - l q) ^ m else 0 := by
    simp only [ite_and, smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  simp only [h1, h2, Finset.smul_sum]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm_cycle

/-- **The traces determine sums of the balances.** Let the traces of the `m`-th powers be the same for the indices `I`,
and let `p` be an index of the type `γ`. Then the sum of the balances of `γ` with the types of the other indices is
zero. -/
theorem sum_of_trace [Fintype F] {m : ℕ} (hm : 0 < m) (p : I) {γ : Γ} (hp : τ p = .inl γ)
    (h : ∀ x : Gauge (Indices τ),
      LinearMap.trace ℂ (Fields (Indices τ) a) (LieModule.toEnd ℂ (Gauge (Indices τ)) (Fields (Indices τ) a) x ^ m) =
        LinearMap.trace ℂ (Gauge (Indices τ)) (LieAlgebra.ad ℂ (Gauge (Indices τ)) x ^ m)) :
    ∑ q, balance a m (.inl γ) (τ q) = balance a m (.inl γ) (.inl γ) := by
  let l : I → ℂ := Pi.single p 1
  have hl (q : I) (f : F) (hq : τ q = .inr f) : l q = 0 :=
    Pi.single_eq_of_ne (fun h' => Sum.inl_ne_inr (hp.symm.trans (h' ▸ hq))) _
  have h1 := trace_test (a := a) hl m
  rw [h, sub_self] at h1
  have h2 (p' q : I) : excess a (τ p') (τ q) • (l p' - l q) ^ m =
      (if p' = p then (excess a (.inl γ) (τ q) : ℂ) else 0) +
        (if q = p then (-1) ^ m * (excess a (τ p') (.inl γ) : ℂ) else 0) -
          if p' = p then if q = p then (balance a m (.inl γ) (.inl γ) : ℂ) else 0 else 0 := by
    by_cases h3 : p' = p <;> by_cases h4 : q = p <;>
      simp [l, h3, h4, hp, hm.ne', zsmul_eq_mul, mul_comm, balance]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  have h3 : ((∑ q, balance a m (.inl γ) (τ q) : ℤ) : ℂ) = balance a m (.inl γ) (.inl γ) := by
    rw [← sub_eq_zero.mp h1.symm, ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [balance]
    push_cast
    rfl
  exact_mod_cast h3

/-- **The criterion.** The traces of the `m`-th powers on the matter fields and in the adjoint representation are the
same for all finite sets of indices if and only if the numbers of the arrows are balanced. For the converse two indices
are enough. -/
theorem trace_iff [Fintype F] {m : ℕ} (hm : 0 < m) : (∀ (I : Type) [Fintype I] (τ : I → Γ ⊕ F) (x : Gauge (Indices τ)),
    LinearMap.trace ℂ (Fields (Indices τ) a) (LieModule.toEnd ℂ (Gauge (Indices τ)) (Fields (Indices τ) a) x ^ m) =
      LinearMap.trace ℂ (Gauge (Indices τ)) (LieAlgebra.ad ℂ (Gauge (Indices τ)) x ^ m)) ↔ Balanced a m := by
  refine ⟨fun h γ c => ?_, fun h I _ τ x => h.trace_eq hm x⟩
  have h1 := sum_of_trace (τ := ![.inl γ, c]) hm 0 rfl (h _ _)
  rw [Fin.sum_univ_two] at h1
  exact add_eq_left.mp h1

/-- **The criterion for one index of a flavour type.** It is enough to know the traces for the finite sets of indices
with exactly one index of the type `f`. For the converse three indices are enough. -/
theorem trace_iff_one [Fintype F] (f : F) {m : ℕ} (hm : 0 < m) :
    (∀ (I : Type) [Fintype I] (τ : I → Γ ⊕ F), sizes τ (.inr f) = 1 → ∀ x : Gauge (Indices τ),
      LinearMap.trace ℂ (Fields (Indices τ) a) (LieModule.toEnd ℂ (Gauge (Indices τ)) (Fields (Indices τ) a) x ^ m) =
        LinearMap.trace ℂ (Gauge (Indices τ)) (LieAlgebra.ad ℂ (Gauge (Indices τ)) x ^ m)) ↔ Balanced a m := by
  refine ⟨fun h γ => ?_, fun h I _ τ _ x => h.trace_eq hm x⟩
  have h0 : balance a m (.inl γ) (.inr f) = 0 := by
    have h1 := sum_of_trace (τ := oneMore (.inr f) fun _ : Fin 1 => .inl γ) hm (some 0) rfl
      (h _ _ (sizes_oneMore fun _ => Sum.inl_ne_inr))
    rw [Fintype.sum_option, Fin.sum_univ_one] at h1
    exact add_eq_right.mp h1
  intro c
  by_cases hc : c = .inr f
  · rw [hc]
    exact h0
  · have h1 := sum_of_trace (τ := oneMore (.inr f) ![.inl γ, c]) hm (some 0) rfl
      (h _ _ (sizes_oneMore fun p => by fin_cases p <;> [exact Sum.inl_ne_inr; exact hc]))
    rw [Fintype.sum_option, Fin.sum_univ_two] at h1
    have h2 : balance a m (.inl γ) (.inr f) + (balance a m (.inl γ) (.inl γ) + balance a m (.inl γ) c) =
      balance a m (.inl γ) (.inl γ) := h1
    rw [h0, zero_add] at h2
    exact add_eq_left.mp h2

end Arrows

end HTProof.Uniform.Quiver
end
