module

public import HTProof.Examples.ChernSimons
public import HTProof.Examples.Coefficients

/-!
# Theories of odd fields with a cubic interaction

Layer D, statement D6 of `SPEC.md`. Let `V` be a complex vector space with a finite basis `b_a` and
a nondegenerate symmetric form `B`, and let `m` be a skew-symmetric bilinear bracket on `V` which is
invariant, `B(m(x,y),z) = B(x,m(y,z))`. The Jacobi identity is not assumed. Take one odd field `c^a`
for each basis vector and the density

  `F = (1/6) ∑ B(m(b_a,b_p),b_q) c^a c^p c^q`   (`density`).

The free theory (`free`) is that of Chern–Simons theory: the matrix of the pairing is `B(b^a, b^p)`,
where `b^a` is the dual basis.

* The classical bracket of `F` with itself is the class of `¼ B(m(c,c), m(c,c))`
  (`selfBracket_density`).
* Such a quartic operator is a total derivative, up to a constant, if and only if the cyclic sums of
  its coefficients vanish (`class_quartic_iff`).
* For `H+T` odd and `T ≥ 2` the density `F` defines a theory if and only if
  `B(m(x,y), m(z,w)) + B(m(x,z), m(w,y)) + B(m(x,w), m(y,z)) = 0` for all vectors `x, y, z, w` of
  the basis (`consistent_iff_basis`).
* This is the Jacobi identity (`cubicOdd_iff`). So a density of this form defines a theory only if
  it is the interaction of the Chern–Simons theory of a Lie algebra. This is the converse of
  `chernSimons`. For the classical `(0,3)` theory it is due to Barnich–Henneaux (hep-th/9304057,
  section 5).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Operator.PairingData GaugeTheory
open scoped Classical

namespace CubicOdd

variable {α : Type} [Fintype α] {H T : ℕ}

section Quartic

variable {V : Type*}

/-- The letter `c^a`, without derivatives. -/
abbrev letter (H : ℕ) (a : α) : Alg (fun _ : α => true) H := jet _ a 0

omit [Fintype α] in
/-- The letters anticommute. -/
theorem letter_anti (a p : α) : letter H a * letter H p = -(letter H p * letter H a) := by
  rw [letter, letter, commute]
  change (-1 : ℂ) • _ = _
  rw [neg_one_smul]

/-- The operator `∑ Q(b_p,b_q,b_r,b_s) c^p c^q c^r c^s`. -/
def quartic (H : ℕ) (b : α → V) (Q : V → V → V → V → ℂ) : Alg (fun _ : α => true) H :=
  ∑ i : α × α, ∑ j : α × α, Q (b i.1) (b i.2) (b j.1) (b j.2) •
    (letter H i.1 * letter H i.2 * (letter H j.1 * letter H j.2))

variable {b : α → V} {Q : V → V → V → V → ℂ}

/-- A quartic operator is zero if the cyclic sums of its coefficients are zero. -/
theorem quartic_eq_zero
    (h : ∀ p q r s, Q (b p) (b q) (b r) (b s) + Q (b p) (b r) (b s) (b q) +
      Q (b p) (b s) (b q) (b r) = 0) : quartic H b Q = 0 := by
  have h1 (p : α) := sum_jacobi (letter H) letter_anti
    (fun q r s => algebraMap ℂ (Alg (fun _ : α => true) H) (Q (b p) (b q) (b r) (b s)))
    fun q r s => by rw [← map_add, ← map_add, h, map_zero]
  simp only [quartic, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← mul_zero (letter H p), ← h1 p]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s _ => ?_
  rw [Algebra.smul_def, Algebra.commutes]
  simp only [mul_assoc]

/-- The derivative of a quartic operator whose coefficients have the symmetries of
`B(m(x,y),m(z,w))`. -/
theorem partialJet_quartic (h1 : ∀ x y z w, Q y x z w = -Q x y z w)
    (h2 : ∀ x y z w, Q z w x y = Q x y z w) (a : α) (m : Fin H → ℕ) :
    Operator.partialJet (fun _ : α => true) a m (quartic H b Q) = if m = 0 then
      trilin (fun q r s => 2 * Q (b a) (b q) (b r) (b s) + 2 * Q (b a) (b s) (b q) (b r))
        (letter H) (letter H) (letter H) else 0 := by
  let G : PairingData α H 1 := ⟨fun _ => true, fun _ _ => 0, fun _ _ h => absurd rfl h⟩
  have hp (y : α → Alg (fun _ : α => true) H) :
      Operator.partialJet (fun _ : α => true) a m (∑ q, letter H q * y q) =
        (if m = 0 then y a else 0) -
          ∑ q, letter H q * Operator.partialJet (fun _ : α => true) a m (y q) :=
    Coefficients.partial_odd G (c := id) Function.injective_id (fun _ => rfl) a m y
  have h0 : quartic H b Q = ∑ p, letter H p * ∑ q, letter H q * ∑ r, letter H r *
      ∑ s, letter H s * algebraMap ℂ _ (Q (b p) (b q) (b r) (b s)) := by
    simp only [quartic, Fintype.sum_prod_type, Finset.mul_sum, ← Algebra.commutes (R := ℂ),
      ← Algebra.smul_def, mul_smul_comm, mul_assoc]
  have h3 : trilin (fun q r s => 2 * Q (b a) (b q) (b r) (b s) + 2 * Q (b a) (b s) (b q) (b r))
      (letter H) (letter H) (letter H) = ∑ q, letter H q * ∑ r, letter H r * ∑ s, letter H s *
        algebraMap ℂ _ (Q (b a) (b q) (b r) (b s) - Q (b q) (b a) (b r) (b s) +
          Q (b q) (b r) (b a) (b s) - Q (b q) (b r) (b s) (b a)) := by
    have h4 (q r s : α) : Q (b a) (b q) (b r) (b s) - Q (b q) (b a) (b r) (b s) +
        Q (b q) (b r) (b a) (b s) - Q (b q) (b r) (b s) (b a) =
        2 * Q (b a) (b q) (b r) (b s) + 2 * Q (b a) (b s) (b q) (b r) := by
      rw [h1 (b a) (b q), h2 (b a) (b s) (b q) (b r), h2 (b s) (b a) (b q) (b r), h1 (b a) (b s)]
      ring
    simp only [h4, trilin, Finset.mul_sum, ← Algebra.commutes (R := ℂ), ← Algebra.smul_def,
      mul_smul_comm, mul_assoc]
  rw [h0, h3]
  simp only [hp, partialJet_scalar, mul_zero, Finset.sum_const_zero, sub_zero]
  split_ifs
  · simp only [map_sub, map_add, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel
  · simp

end Quartic

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {B : LinearMap.BilinForm ℂ V}

section Free

variable (ho : Odd (H + T)) (hB : B.Nondegenerate) (b : Module.Basis α ℂ V)

/-- The free theory with an odd field `c^a` for each vector `b_a` of a basis of `V`. The pairing is
`B(b^a, b^p)`, where `b^a` is the dual basis. -/
abbrev free : PairingData α H T where
  odd _ := true
  pair a p := B (B.dualBasis hB b a) (B.dualBasis hB b p)
  parity _ _ _ := by
    obtain ⟨m, hm⟩ := ho
    rw [show H + T - 1 = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
    exact neg_one_sq

/-- The pairing is symmetric. -/
theorem free_compatible (hs : B.IsSymm) : (free ho hB b).fields.Compatible := by
  intro a p
  change B _ _ = (-1 : ℂ) ^ (H + T) * -1 * B _ _
  rw [ho.neg_one_pow, neg_mul_neg, one_mul, one_mul, hs.eq]

/-- **The class of a quartic operator.** If the coefficients have the symmetries of
`B(m(x,y),m(z,w))`, the operator `∑ Q(b_p,b_q,b_r,b_s) c^p c^q c^r c^s` is a total derivative, up to
a constant, if and only if the cyclic sums of the coefficients vanish. -/
theorem class_quartic_iff {Q : V → V → V → V → ℂ} (h1 : ∀ x y z w, Q y x z w = -Q x y z w)
    (h2 : ∀ x y z w, Q z w x y = Q x y z w) :
    (free ho hB b).localClass (quartic H b Q) = 0 ↔ ∀ p q r s, Q (b p) (b q) (b r) (b s) +
      Q (b p) (b r) (b s) (b q) + Q (b p) (b s) (b q) (b r) = 0 := by
  refine ⟨fun h p q r s => ?_, fun h => by rw [quartic_eq_zero h, map_zero]⟩
  have h3 := PairingData.euler_class _ p h
  change Operator.euler (fun _ : α => true) p (quartic H b Q) = 0 at h3
  rw [euler_partial _ _ _ fun m hm => by rw [partialJet_quartic h1 h2, ite_eq_right hm],
    partialJet_quartic h1 h2, ite_eq_left rfl] at h3
  have h4 := Coefficients.cubic_class (c := id) (free ho hB b) Function.injective_id
    (fun _ => rfl) ((congrArg _ h3).trans (map_zero _)) q r s
  have h5 (x y z w : V) : Q x y w z = -Q x y z w := by rw [h2 w z, h1, h2]
  simp only [h5 (b p) (b r) (b s) (b q), h5 (b p) (b s) (b q) (b r), h5 (b p) (b q) (b r) (b s)]
    at h4
  linear_combination (1 / 8 : ℂ) * h4

/-- Contraction with the pairing. -/
theorem contract (u v : V) : ∑ a, ∑ p, B (B.dualBasis hB b a) (B.dualBasis hB b p) *
    (B u (b a) * B v (b p)) = B u v := by
  conv_rhs => rw [← (B.dualBasis hB b).sum_repr u, ← (B.dualBasis hB b).sum_repr v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.BilinForm.dualBasis_repr_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-- Contraction of two sums with coefficients in `V`. -/
theorem contract_sum {A β : Type*} [Ring A] [Algebra ℂ A] [Fintype β] (u : β → V) (x : β → A) :
    ∑ a, ∑ p, B (B.dualBasis hB b a) (B.dualBasis hB b p) •
      ((∑ i, B (u i) (b a) • x i) * ∑ j, B (u j) (b p) • x j) =
      ∑ i, ∑ j, B (u i) (u j) • (x i * x j) := by
  simp only [← contract hB b (u _) (u _), Finset.sum_smul, Finset.sum_mul_sum,
    Finset.smul_sum, smul_mul_smul_comm, smul_smul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]

end Free

section Density

variable (H) (B) (b : Module.Basis α ℂ V) (m : V →ₗ[ℂ] V →ₗ[ℂ] V)

/-- The density `(1/6) ∑ B(m(b_a,b_p),b_q) c^a c^p c^q`. -/
def density : Alg (fun _ : α => true) H :=
  (6 : ℂ)⁻¹ • ∑ a, ∑ p, ∑ q, B (m (b a) (b p)) (b q) • (letter H a * letter H p * letter H q)

variable {H B} (ho : Odd (H + T)) (hB : B.Nondegenerate) (hs : B.IsSymm)
  {m} (hm : ∀ x y, m y x = -m x y) (hi : ∀ x y z, B (m x y) z = B x (m y z))

include ho in
/-- The density is odd, like `H+T`. -/
theorem density_parity : Homogeneous (fun _ : α => true) (H + T) (density H B b m) := by
  refine Homogeneous.smul _ (Homogeneous.sum _ fun a _ => Homogeneous.sum _ fun p _ =>
    Homogeneous.sum _ fun q _ => Homogeneous.smul _ ?_)
  refine (((homogeneous_jet _ a 0).mul (homogeneous_jet _ p 0)).mul
    (homogeneous_jet _ q 0)).congr ?_
  rw [ho.neg_one_pow]
  exact Odd.neg_one_pow ⟨1, rfl⟩

include hs hm hi in
/-- The variational derivative of the density is `(1/2) ∑ B(m(b_p,b_q),b_a) c^p c^q`. -/
theorem euler_density (a : α) : Operator.euler (fun _ : α => true) a (density H B b m) =
    (2 : ℂ)⁻¹ • ∑ i : α × α, B (m (b i.1) (b i.2)) (b a) • (letter H i.1 * letter H i.2) := by
  have h (p q : α) : B (m (b a) (b p)) (b q) - B (m (b p) (b a)) (b q) + B (m (b p) (b q)) (b a) =
      3 * B (m (b p) (b q)) (b a) := by
    rw [hm (b a) (b p), map_neg, LinearMap.neg_apply, hi, hs.eq (b a)]
    ring
  rw [density, map_smul, ChernSimons.euler_cubic, Fintype.sum_prod_type]
  simp only [h, mul_smul, ← Finset.smul_sum]
  rw [smul_smul]
  norm_num

include hs hm hi in
/-- **The classical bracket of the density with itself** is the class of
`¼ B(m(c,c), m(c,c))`. -/
theorem selfBracket_density : (free ho hB b).selfBracket (density H B b m) =
    (4 : ℂ)⁻¹ • (free ho hB b).localClass
      (quartic H b fun x y z w => B (m x y) (m z w)) := by
  change ∑ a, ∑ p, B (B.dualBasis hB b a) (B.dualBasis hB b p) • (free ho hB b).localClass
    (Operator.euler _ a (density H B b m) * Operator.euler _ p (density H B b m)) = _
  simp only [← map_smul, ← map_sum, euler_density b hs hm hi, smul_mul_smul_comm,
    smul_comm _ ((2 : ℂ)⁻¹ * 2⁻¹), ← Finset.smul_sum]
  rw [contract_sum, quartic]
  norm_num

include hs hm in
/-- The coefficients of the quartic operator have the symmetries which are used above. -/
theorem quartic_symm (x y z w : V) : B (m y x) (m z w) = -B (m x y) (m z w) ∧
    B (m z w) (m x y) = B (m x y) (m z w) :=
  ⟨by rw [hm x y, map_neg, LinearMap.neg_apply], hs.eq _ _⟩

include hs hm hi in
/-- **Theories of odd fields with a cubic interaction.** Let `H+T` be odd and `T ≥ 2`. The density
`(1/6) B(m(c,c),c)` defines a theory if and only if
`B(m(x,y), m(z,w)) + B(m(x,z), m(w,y)) + B(m(x,w), m(y,z)) = 0` for all basis vectors. -/
theorem consistent_iff_basis (hT : 2 ≤ T) : (free ho hB b).Consistent (density H B b m) ↔
    ∀ p q r s, B (m (b p) (b q)) (m (b r) (b s)) + B (m (b p) (b r)) (m (b s) (b q)) +
      B (m (b p) (b s)) (m (b q) (b r)) = 0 := by
  rw [(free ho hB b).consistent_iff_classical hT (free_compatible ho hB b hs)
      (density_parity b ho), selfBracket_density b ho hB hs hm hi,
    smul_eq_zero_iff_right (by norm_num : (4 : ℂ)⁻¹ ≠ 0)]
  exact class_quartic_iff ho hB b (Q := fun x y z w => B (m x y) (m z w))
    (fun x y z w => (quartic_symm hs hm x y z w).1)
    fun x y z w => (quartic_symm hs hm x y z w).2

include hB hi in
/-- The Jacobi identity in terms of the form and of a basis. -/
theorem jacobi_iff :
    (∀ p q r s, B (m (b p) (b q)) (m (b r) (b s)) + B (m (b p) (b r)) (m (b s) (b q)) +
      B (m (b p) (b s)) (m (b q) (b r)) = 0) ↔
        ∀ x y z, m x (m y z) + m y (m z x) + m z (m x y) = 0 := by
  constructor
  · intro h
    have h1 (p q r : α) : m (b p) (m (b q) (b r)) + m (b q) (m (b r) (b p)) +
        m (b r) (m (b p) (b q)) = 0 := by
      refine hB.2 _ fun x => ?_
      rw [← b.sum_repr x]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [map_add, map_add, ← hi (b s) (b p), ← hi (b s) (b q), ← hi (b s) (b r), h, smul_zero]
    have h2 (p q : α) (z : V) : m (b p) (m (b q) z) + m (b q) (m z (b p)) +
        m z (m (b p) (b q)) = 0 := by
      rw [← b.sum_repr z]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun r _ => by rw [← smul_add, ← smul_add, h1, smul_zero]
    have h3 (p : α) (y z : V) : m (b p) (m y z) + m y (m z (b p)) + m z (m (b p) y) = 0 := by
      rw [← b.sum_repr y]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun r _ => by rw [← smul_add, ← smul_add, h2, smul_zero]
    intro x y z
    rw [← b.sum_repr x]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => by rw [← smul_add, ← smul_add, h3, smul_zero]
  · intro h p q r s
    rw [hi, hi, hi, ← map_add, ← map_add, h, map_zero]

include hs hm hi in
/-- **The converse of `chernSimons`.** Let `H+T` be odd and `T ≥ 2`. With the pairing `B⁻¹`, which
is nondegenerate, the density `(1/6) B(m(c,c),c)` defines a theory if and only if `m` is the bracket
of a Lie algebra. -/
theorem cubicOdd_iff (hT : 2 ≤ T) : (free ho hB b).Consistent (density H B b m) ↔
    ∀ x y z, m x (m y z) + m y (m z x) + m z (m x y) = 0 :=
  (consistent_iff_basis b ho hB hs hm hi hT).trans (jacobi_iff b hB hi)

end Density

end CubicOdd

end HTProof.Pairing.Examples
end
