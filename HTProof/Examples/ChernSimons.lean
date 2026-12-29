module

public import HTProof.Examples.Consistency
public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Theories of Chern–Simons type

Layer D, statement D6 of `SPEC.md`. Let `L` be a complex Lie algebra with a finite basis `b_a` and
a nondegenerate symmetric invariant form `B`. Take one odd field `c^a` for each basis vector,
paired by the inverse of the matrix of `B` (`ChernSimons.free`). This free theory is nondegenerate
(`ChernSimons.free_nondegenerate`), and the pairing has the right parity because `H+T` is assumed
to be odd. By the invariance of `B` and the Jacobi identity the density

  `F = (1/6) ∑ B(⁅b_a, b_p⁆, b_q) c^a c^p c^q`   (`ChernSimons.density`)

solves the classical master equation in all these dimensions (`ChernSimons.selfBracket_density`).
If `T ≥ 2` this is the only condition, so `F` defines a theory (`chernSimons`). Examples are
semisimple Lie algebras with any nonzero multiple of the Killing form (`chernSimons_killing`,
`chernSimons_semisimple`), and `gl_n` with the form `k tr(XY) + l tr(X) tr(Y)`, where `k` and
`k + n l` are not zero (`chernSimons_gl`).

`(H,T) = (0,3)` is Chern–Simons theory, in the form of Alexandrov–Kontsevich–Schwarz–Zaboronsky
(hep-th/9502010), and `(1,2)` is four-dimensional Chern–Simons theory with the one-form `dz`
(Costello, arXiv:1303.2632). For `H+T > 3` the fields and the density have a parity but no integer
degree. The existence of these theories is known: Axelrod–Singer (hep-th/9110056, hep-th/9304087)
for `(0,3)`, at acyclic flat connections of compact groups on closed three-manifolds, Costello
(arXiv:0706.1533, Theorem 15.2.1), who follows Kontsevich, for `H = 0` and `T ≥ 2`, Costello
(arXiv:1303.2632, Theorem 5.2.1) for `(1,2)` and semisimple `L`, and Wang–Williams
(arXiv:2407.08667v3, Corollary 3.28) for all `T ≥ 2`. For `T ≤ 1` only the classical master equation
is proved here. In dimension `(2,1)` Wang–Williams expect an anomaly at two loops (introduction). In
dimension `(3,0)` there is one at one loop in general (Costello–Li, arXiv:1505.06703, section 1).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator
open scoped Classical

variable {α : Type} [Fintype α] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {B : LinearMap.BilinForm ℂ L} {H T : ℕ}

namespace ChernSimons

section Free

variable (ho : Odd (H + T)) (hB : B.Nondegenerate) (b : Module.Basis α ℂ L)

/-- The free theory with an odd field `c^a` for each vector `b_a` of a basis of `L`. The pairing
is the inverse of the matrix of `B`, given by the values of `B` on the dual basis. -/
abbrev free : PairingData α H T where
  odd _ := true
  pair a p := B (B.dualBasis hB b a) (B.dualBasis hB b p)
  parity _ _ _ := by
    obtain ⟨m, hm⟩ := ho
    rw [show H + T - 1 = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
    exact neg_one_sq

/-- The matrix of the pairing is the inverse of the transposed matrix of `B`. -/
theorem free_inverse (a p : α) :
    ∑ q, (free ho hB b).pair a q * B (b p) (b q) = if p = a then 1 else 0 := by
  rw [← LinearMap.BilinForm.apply_dualBasis_left hB b a p]
  conv_rhs => rw [← (B.dualBasis hB b).sum_repr (b p)]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.BilinForm.dualBasis_repr_apply, mul_comm]

/-- The pairing is symmetric, as it has to be for odd fields and `H+T` odd. -/
theorem free_compatible (hs : B.IsSymm) : (free ho hB b).fields.Compatible := by
  intro a p
  change B _ _ = (-1 : ℂ) ^ (H + T) * -1 * B _ _
  rw [ho.neg_one_pow, neg_mul_neg, one_mul, one_mul, hs.eq]

/-- No linear combination of the fields is unpaired. -/
theorem free_nondegenerate : (free ho hB b).Nondegenerate := by
  intro v hv
  funext p
  calc v p = ∑ a, v a * ∑ q, (free ho hB b).pair a q * B (b p) (b q) := by
        simp [free_inverse ho hB b]
    _ = ∑ q, (∑ a, v a * (free ho hB b).pair a q) * B (b p) (b q) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun q _ => by rw [hv q, zero_mul]

/-- Contraction with the pairing gives back the form. -/
theorem contract (u v : L) :
    ∑ a, ∑ p, B (B.dualBasis hB b a) (B.dualBasis hB b p) * (B u (b a) * B v (b p)) = B u v := by
  conv_rhs => rw [← (B.dualBasis hB b).sum_repr u, ← (B.dualBasis hB b).sum_repr v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.BilinForm.dualBasis_repr_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-- Contraction of two sums with coefficients in `L`. -/
theorem contract_sum {A β : Type*} [Ring A] [Algebra ℂ A] [Fintype β] (u : β → L) (x : β → A) :
    ∑ a, ∑ p, B (B.dualBasis hB b a) (B.dualBasis hB b p) •
      ((∑ i, B (u i) (b a) • x i) * ∑ j, B (u j) (b p) • x j) =
      ∑ i, ∑ j, B (u i) (u j) • (x i * x j) := by
  simp only [← contract hB b (u _) (u _), Finset.sum_smul, Finset.sum_mul_sum, Finset.smul_sum,
    smul_mul_smul_comm, smul_smul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]

end Free

section Letters

/-- The letter `c^a`, without derivatives. -/
abbrev ghost (H : ℕ) (a : α) : Alg (fun _ : α => true) H := jet _ a 0

omit [Fintype α] in
/-- The letters anticommute. -/
theorem ghost_anti (a p : α) : ghost H a * ghost H p = -(ghost H p * ghost H a) := by
  rw [ghost, ghost, commute]
  change (-1 : ℂ) • _ = _
  rw [neg_one_smul]

omit [Fintype α] in
/-- The left derivatives of a product of three letters. -/
theorem partialJet_ghosts (a p q r : α) (m : Fin H → ℕ) :
    Operator.partialJet (fun _ : α => true) a m (ghost H p * ghost H q * ghost H r) =
      if m = 0 then (if p = a then ghost H q * ghost H r else 0) -
        (if q = a then ghost H p * ghost H r else 0) +
        (if r = a then ghost H p * ghost H q else 0) else 0 := by
  have ht (p : α) : twist (fun _ : α => true) 1 (ghost H p) = -ghost H p := by
    rw [twist_homogeneous 1 (homogeneous_jet _ p 0)]
    change (-1 : ℂ) ^ (1 * 1) • _ = _
    rw [mul_one, pow_one, neg_one_smul]
  have hj (p : α) : Operator.partialJet (fun _ : α => true) a m (ghost H p) =
      if m = 0 then (if p = a then 1 else 0) else 0 := by
    rw [partialJet_jet]
    by_cases hm : m = 0 <;> by_cases hp : p = a <;> simp [hm, hp, Ne.symm]
  rw [partialJet_mul, partialJet_mul, hj, hj, hj]
  change (_ + twist (fun _ : α => true) 1 _ * _) * _ + twist (fun _ : α => true) 1 _ * _ = _
  rw [map_mul, ht, ht]
  split_ifs <;> noncomm_ring

/-- The variational derivative of a cubic density in odd fields. -/
theorem euler_cubic (y : α → α → α → ℂ) (a : α) :
    Operator.euler (fun _ : α => true) a
      (∑ p, ∑ q, ∑ r, y p q r • (ghost H p * ghost H q * ghost H r)) =
      ∑ p, ∑ q, (y a p q - y p a q + y p q a) • (ghost H p * ghost H q) := by
  have h (m : Fin H → ℕ) : Operator.partialJet (fun _ : α => true) a m
      (∑ p, ∑ q, ∑ r, y p q r • (ghost H p * ghost H q * ghost H r)) =
      if m = 0 then ∑ p, ∑ q, (y a p q - y p a q + y p q a) • (ghost H p * ghost H q) else 0 := by
    simp only [map_sum, map_smul, partialJet_ghosts]
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte, smul_add, smul_sub, smul_ite, smul_zero, add_smul, sub_smul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hm]
  rw [euler_partial _ _ _ fun m hm => by rw [h, ite_eq_right hm], h, ite_eq_left rfl]

end Letters

section Density

/-- The density `(1/6) ∑ B(⁅b_a, b_p⁆, b_q) c^a c^p c^q`. -/
def density (H : ℕ) (B : LinearMap.BilinForm ℂ L) (b : Module.Basis α ℂ L) :
    Alg (fun _ : α => true) H :=
  (6 : ℂ)⁻¹ • ∑ a, ∑ p, ∑ q, B ⁅b a, b p⁆ (b q) • (ghost H a * ghost H p * ghost H q)

variable (ho : Odd (H + T)) (hB : B.Nondegenerate) (hs : B.IsSymm)
  (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (b : Module.Basis α ℂ L)

include ho in
/-- The density is odd, like `H+T`. -/
theorem density_parity : Homogeneous (fun _ : α => true) (H + T) (density H B b) := by
  refine Homogeneous.smul _ (Homogeneous.sum _ fun a _ => Homogeneous.sum _ fun p _ =>
    Homogeneous.sum _ fun q _ => Homogeneous.smul _ ?_)
  refine (((homogeneous_jet _ a 0).mul (homogeneous_jet _ p 0)).mul
    (homogeneous_jet _ q 0)).congr ?_
  rw [ho.neg_one_pow]
  exact Odd.neg_one_pow ⟨1, rfl⟩

include hs hi in
/-- The variational derivative of the density is `(1/2) ∑ B(⁅b_p, b_q⁆, b_a) c^p c^q`. -/
theorem euler_density (a : α) : Operator.euler (fun _ : α => true) a (density H B b) =
    (2 : ℂ)⁻¹ • ∑ i : α × α, B ⁅b i.1, b i.2⁆ (b a) • (ghost H i.1 * ghost H i.2) := by
  have h (p q : α) : B ⁅b a, b p⁆ (b q) - B ⁅b p, b a⁆ (b q) + B ⁅b p, b q⁆ (b a) =
      3 * B ⁅b p, b q⁆ (b a) := by
    rw [← lie_skew (b p) (b a), map_neg, LinearMap.neg_apply, hi, hs.eq (b a)]
    ring
  rw [density, map_smul, euler_cubic, Fintype.sum_prod_type]
  simp only [h, mul_smul, ← Finset.smul_sum]
  rw [smul_smul]
  norm_num

include hi in
/-- The Jacobi identity in odd letters. -/
theorem jacobi_sum {A : Type*} [Ring A] [Algebra ℂ A] (c : α → A)
    (hc : ∀ a p, c a * c p = -(c p * c a)) : ∑ i : α × α, ∑ j : α × α,
      B ⁅b i.1, b i.2⁆ ⁅b j.1, b j.2⁆ • (c i.1 * c i.2 * (c j.1 * c j.2)) = 0 := by
  have h (p : α) := sum_jacobi c hc
    (fun q m n => algebraMap ℂ A (B (b p) ⁅b q, ⁅b m, b n⁆⁆)) fun q m n => by
      rw [← map_add, ← map_add, ← map_add, ← map_add, lie_jacobi, map_zero, map_zero]
  simp only [Fintype.sum_prod_type, hi]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← mul_zero (c p), ← h p]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => ?_
  rw [Algebra.smul_def, Algebra.commutes]
  simp only [mul_assoc]

include hs hi in
/-- The classical master equation. -/
theorem selfBracket_density : (free ho hB b).selfBracket (density H B b) = 0 := by
  change ∑ a, ∑ p, B (B.dualBasis hB b a) (B.dualBasis hB b p) • (free ho hB b).localClass
    (Operator.euler _ a (density H B b) * Operator.euler _ p (density H B b)) = 0
  simp only [← map_smul, ← map_sum, euler_density hs hi, smul_mul_smul_comm,
    smul_comm _ ((2 : ℂ)⁻¹ * 2⁻¹), ← Finset.smul_sum]
  rw [contract_sum, jacobi_sum hi b _ ghost_anti, smul_zero, map_zero]

end Density

end ChernSimons

open ChernSimons

/-- **Theories of Chern–Simons type.** A Lie algebra with a nondegenerate symmetric invariant form
defines a theory if `H+T` is odd and there are at least two topological directions. -/
theorem chernSimons (hT : 2 ≤ T) (ho : Odd (H + T)) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (b : Module.Basis α ℂ L) :
    (free ho hB b).Consistent (density H B b) :=
  (free ho hB b).consistent_of_classical hT (free_compatible ho hB b hs) (density_parity ho b)
    (selfBracket_density ho hB hs hi b)

section Semisimple

variable {k : ℂ} (hk : k ≠ 0)

include hk in
/-- A nonzero multiple of a nondegenerate Killing form is nondegenerate. -/
theorem ChernSimons.killing_nondegenerate [LieAlgebra.IsKilling ℂ L] :
    (k • killingForm ℂ L).Nondegenerate := by
  have h := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L
  exact ⟨fun x hx => h.1 x fun y => (mul_eq_zero.mp (hx y)).resolve_left hk,
    fun y hy => h.2 y fun x => (mul_eq_zero.mp (hy x)).resolve_left hk⟩

/-- A Lie algebra with nondegenerate Killing form defines a theory for every nonzero complex
multiple `k` of the Killing form. -/
theorem chernSimons_killing [LieAlgebra.IsKilling ℂ L] (hT : 2 ≤ T) (ho : Odd (H + T))
    (b : Module.Basis α ℂ L) :
    (free ho (killing_nondegenerate hk) b).Consistent (density H (k • killingForm ℂ L) b) :=
  chernSimons hT ho _ ⟨fun x y => congrArg (k * ·) (LieModule.traceForm_comm ℂ L L x y)⟩
    (fun x y z => congrArg (k * ·) (LieModule.traceForm_apply_lie_apply ℂ L L x y z)) b

/-- **Chern–Simons theories of semisimple Lie algebras**, for every nonzero complex multiple `k` of
the Killing form. Independent levels of the simple factors are covered by `chernSimons`. By Cartan's
criterion the Killing form is nondegenerate. -/
theorem chernSimons_semisimple [Module.Finite ℂ L] [LieAlgebra.IsSemisimple ℂ L] (hT : 2 ≤ T)
    (ho : Odd (H + T)) (b : Module.Basis α ℂ L) :
    (free ho (killing_nondegenerate hk) b).Consistent (density H (k • killingForm ℂ L) b) :=
  chernSimons_killing hk hT ho b

end Semisimple

section GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] {k l : ℂ}

variable (k l) in
/-- The form `k tr(XY) + l tr(X) tr(Y)` on `gl_n`. -/
def ChernSimons.matrixForm : LinearMap.BilinForm ℂ (Matrix n n ℂ) :=
  LinearMap.mk₂ ℂ (fun X Y => k * (X * Y).trace + l * (X.trace * Y.trace))
    (fun X X' Y => by simp only [add_mul, Matrix.trace_add]; ring)
    (fun c X Y => by simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; ring)
    (fun X Y Y' => by simp only [mul_add, Matrix.trace_add]; ring)
    (fun c X Y => by simp only [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]; ring)

theorem ChernSimons.matrixForm_apply (X Y : Matrix n n ℂ) :
    matrixForm k l X Y = k * (X * Y).trace + l * (X.trace * Y.trace) := rfl

theorem ChernSimons.matrixForm_symm : (matrixForm (n := n) k l).IsSymm := ⟨fun X Y => by
  rw [matrixForm_apply, matrixForm_apply, Matrix.trace_mul_comm, mul_comm X.trace]⟩

theorem ChernSimons.matrixForm_invariant [DecidableEq n] (X Y Z : Matrix n n ℂ) :
    matrixForm k l ⁅X, Y⁆ Z = matrixForm k l X ⁅Y, Z⁆ := by
  have h : (Y * (X * Z)).trace = (X * (Z * Y)).trace := by rw [Matrix.trace_mul_comm Y, mul_assoc]
  simp only [matrixForm_apply, Ring.lie_def, sub_mul, mul_sub, Matrix.trace_sub, mul_assoc, h,
    Matrix.trace_mul_comm X Y, Matrix.trace_mul_comm Y Z]
  ring

theorem ChernSimons.matrixForm_nondegenerate (hk : k ≠ 0) (hl : k + Fintype.card n * l ≠ 0) :
    (matrixForm (n := n) k l).Nondegenerate := by
  have h (X : Matrix n n ℂ) (hX : ∀ Y, matrixForm k l X Y = 0) : X = 0 := by
    have h1 : k • X + (l * X.trace) • (1 : Matrix n n ℂ) = 0 :=
      Matrix.ext_iff_trace_mul_right.mpr fun Y => by
        rw [zero_mul, Matrix.trace_zero, ← hX Y, matrixForm_apply]
        simp [add_mul, mul_assoc]
    have h2 := congrArg Matrix.trace h1
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      Matrix.trace_zero] at h2
    have h3 : (k + Fintype.card n * l) * X.trace = 0 := by linear_combination h2
    rw [(mul_eq_zero.mp h3).resolve_left hl, mul_zero, zero_smul, add_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_left hk
  exact ⟨h, fun Y hY => h Y fun X => (matrixForm_symm.eq _ _).trans (hY X)⟩

/-- **Chern–Simons theories of `gl_n`**, with a level `k ≠ 0` for `sl_n` and a level
`n (k + n l) ≠ 0` for the centre. -/
theorem chernSimons_gl [DecidableEq n] (hT : 2 ≤ T) (ho : Odd (H + T)) (hk : k ≠ 0)
    (hl : k + Fintype.card n * l ≠ 0) (b : Module.Basis α ℂ (Matrix n n ℂ)) :
    (free ho (matrixForm_nondegenerate hk hl) b).Consistent (density H (matrixForm k l) b) :=
  chernSimons hT ho _ matrixForm_symm matrixForm_invariant b

end GeneralLinear

end HTProof.Pairing.Examples
end
