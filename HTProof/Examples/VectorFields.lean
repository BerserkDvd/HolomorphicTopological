module

public import HTProof.Examples.Consistency

/-!
# Holomorphic vector fields as a gauge algebra

Layer D, statement D6 of `SPEC.md`. Theories of BF type on `ℝ^T × ℂ^H` whose gauge algebra consists
of holomorphic vector fields, or of functions with a Poisson bracket. Their interactions contain
holomorphic derivatives. Each of them exists if `T ≥ 1`, for every `H` unless `H` is given.

* `vectorFields`: odd ghosts `c^i`, the components of a vector field, with `𝒬 c^j = ∑ c^i ∂_i c^j`,
  and matter fields `X^r` of any parities with `𝒬 X^r = ∑ c^i ∂_i X^r`.
* `tensorFields`: the matter fields are the components of a tensor field, whose type is given by a
  representation of `𝔤𝔩_H`, and `𝒬 X` is the Lie derivative of `X` along `c`.
* `tensorDensities`: the case of densities of any weights, for `H = 1` with
  `𝒬 X^r = c ∂X^r + w_r (∂c) X^r`.
* `virasoro`: for `H = 1` and `T` odd the vector field `c` alone, with the central term `k c ∂³c`.
* `hamiltonian`: one odd ghost `c` with `𝒬 c = ½ {c,c}`, for the Poisson bracket
  `{x,y} = ∑ ω^ij ∂_i x ∂_j y` of a constant bivector.
* `hamiltonianMatter`: in addition matter fields of any parities with `𝒬 X^r = {c,X^r}`.

The common step of the proofs of `𝒬² = 0` is that the square of an odd vector field is a vector
field, because its terms of order two cancel (`VectorFields.nabla_nabla`).

Without matter `vectorFields` is the BF theory of the local Lie algebra of holomorphic vector fields
on `ℝ^T × ℂ^H` of Gwilliam–Rabinovich–Williams (arXiv:2107.06734, Example 2.2). For `(H,T) = (1,1)`
its interaction is `b c ∂c`. With the central term it is the theory of the Virasoro Poisson vertex
algebra of Khan–Zeng (arXiv:2502.13227, equation (3.21)) at central charge `24 k`. `hamiltonian` is
the Poisson BF theory of Elliott–Williams (arXiv:2008.02302, Definition 2.5). For the standard `ω`
they prove that it can be quantized for `T` even and for `T = 1, 3, 5` (Theorem 3.4), and they
conjecture that for `(H,T) = (2,1)` it is the twist of five-dimensional `N=1` supergravity.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator
open scoped Classical

namespace VectorFields

variable {H T : ℕ}

section Operators

variable {ι : Type} {odd : ι → Bool}

/-- The holomorphic derivative `∂_i`. -/
abbrev del (i : Fin H) : Alg odd H →ₗ[ℂ] Alg odd H := (derivatives odd H).D i

/-- Odd operators anticommute. -/
theorem odd_swap {x y : Alg odd H} (hx : Homogeneous odd 1 x) (hy : Homogeneous odd 1 y) :
    x * y = -(y * x) := by
  rw [homogeneous_commute hx hy, mul_one, pow_one, neg_one_smul]

/-- The derivative `∑_i v^i ∂_i x` of an operator along the vector field with components `v^i`. -/
def nabla (v : Fin H → Alg odd H) : Alg odd H →ₗ[ℂ] Alg odd H where
  toFun x := ∑ i, v i * del i x
  map_add' x y := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' z x := by simp only [map_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

theorem nabla_apply (v : Fin H → Alg odd H) (x : Alg odd H) :
    nabla v x = ∑ i, v i * del i x := rfl

variable {v : Fin H → Alg odd H}

theorem del_nabla (i : Fin H) (x : Alg odd H) :
    del i (nabla v x) = ∑ k, del i (v k) * del k x + nabla v (del i x) := by
  simp only [nabla_apply, map_sum, Derivatives.leibniz, Finset.sum_add_distrib,
    derivatives_commute odd i]

section Odd

variable (hv : ∀ i, Homogeneous odd 1 (v i))

include hv

theorem homogeneous_nabla {k : ℕ} {x : Alg odd H} (hx : Homogeneous odd k x) :
    Homogeneous odd (k + 1) (nabla v x) := by
  rw [nabla_apply, add_comm]
  exact Homogeneous.sum _ fun i _ => (hv i).mul (hx.derivative i)

/-- An odd vector field is an odd derivation. -/
theorem nabla_mul {x : Alg odd H} (hx : Homogeneous odd 1 x) (y : Alg odd H) :
    nabla v (x * y) = nabla v x * y - x * nabla v y := by
  simp only [nabla_apply, Derivatives.leibniz, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum, ← mul_assoc, odd_swap (hv _) hx, neg_mul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- The square of an odd vector field is the vector field with components `v(v^i)`: the terms of
order two cancel. -/
theorem nabla_nabla (x : Alg odd H) : nabla v (nabla v x) = ∑ i, nabla v (v i) * del i x := by
  have h := sum_symmetric v (fun a b => odd_swap (hv a) (hv b)) (fun a b => del b (del a x))
    (fun a b => derivatives_commute odd b a x)
  rw [nabla_apply v (nabla v x)]
  simp only [del_nabla, mul_add, Finset.sum_add_distrib]
  simp only [nabla_apply, Finset.mul_sum, Finset.sum_mul, ← mul_assoc, h, add_zero]
  exact Finset.sum_comm

end Odd

section Jacobian

variable {β : Type} (ρ : Matrix (Fin H) (Fin H) ℂ →ₗ[ℂ] Matrix β β ℂ)

/-- The matrix `∑ ∂_i v^j ρ(E_ij)`. The Lie derivative along `v` of a tensor field of type `ρ` is
the derivative `nabla v` of its components plus their product with this matrix. -/
def jacobian (v : Fin H → Alg odd H) (r q : β) : Alg odd H :=
  ∑ i, ∑ j, ρ (Matrix.single i j 1) r q • del i (v j)

variable (hv : ∀ i, Homogeneous odd 1 (v i))

include hv

theorem homogeneous_jacobian (r q : β) : Homogeneous odd 1 (jacobian ρ v r q) :=
  Homogeneous.sum _ fun i _ => Homogeneous.sum _ fun j _ => ((hv j).derivative i).smul _

/-- The square of the matrix of a representation. The products `ρ(E_a) ρ(E_b)` and `ρ(E_a E_b)`
differ by a symmetric function of `a` and `b`, which does not contribute. -/
theorem jacobian_mul [Fintype β] (hρ : ∀ m n, ρ (m * n - n * m) = ρ m * ρ n - ρ n * ρ m) (r q : β) :
    ∑ p, jacobian ρ v r p * jacobian ρ v p q =
      ∑ i, ∑ j, ρ (Matrix.single i j 1) r q • ∑ k, del i (v k) * del k (v j) := by
  let E (a : Fin H × Fin H) : Matrix (Fin H) (Fin H) ℂ := Matrix.single a.1 a.2 1
  let J (a : Fin H × Fin H) : Alg odd H := del a.1 (v a.2)
  have h := sum_symmetric J (fun a b => odd_swap ((hv _).derivative _) ((hv _).derivative _))
    (fun a b => algebraMap ℂ _ ((ρ (E a) * ρ (E b)) r q - ρ (E a * E b) r q)) (fun a b => by
      have h := congrFun (congrFun (hρ (E a) (E b)) r) q
      rw [map_sub, Matrix.sub_apply, Matrix.sub_apply] at h
      congr 1
      linear_combination -h)
  have h1 : ∑ p, jacobian ρ v r p * jacobian ρ v p q =
      ∑ a, ∑ b, (ρ (E a) * ρ (E b)) r q • (J a * J b) := by
    have hj (r q : β) : jacobian ρ v r q = ∑ a, ρ (E a) r q • J a :=
      (Fintype.sum_prod_type fun a => ρ (E a) r q • J a).symm
    simp only [hj, Finset.sum_mul_sum, smul_mul_smul_comm, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h2 : ∑ i, ∑ j, ρ (Matrix.single i j 1) r q • ∑ k, del i (v k) * del k (v j) =
      ∑ a, ∑ b, ρ (E a * E b) r q • (J a * J b) := by
    have he (i j k l : Fin H) : ρ (Matrix.single i j 1 * Matrix.single k l 1) r q =
        if j = k then ρ (Matrix.single i l 1) r q else 0 := by
      split_ifs with h
      · rw [h, Matrix.single_mul_single_same, one_mul]
      · rw [Matrix.single_mul_single_of_ne 1 i j k h, map_zero, Matrix.zero_apply]
    simp only [Fintype.sum_prod_type, E, J, he, Finset.smul_sum, ite_smul, zero_smul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h1, h2, ← sub_eq_zero, ← h]
  simp only [← Finset.sum_sub_distrib, ← sub_smul, ← Algebra.commutes, ← Algebra.smul_def]

end Jacobian

section Poisson

variable (ω : Fin H → Fin H → ℂ)

/-- The Poisson bracket `{x,y} = ∑ ω^ij ∂_i x ∂_j y` of a constant bivector. -/
def poisson (x y : Alg odd H) : Alg odd H := ∑ i, ∑ j, ω i j • (del i x * del j y)

theorem poisson_smul (z : ℂ) (x y : Alg odd H) : poisson ω (z • x) y = z • poisson ω x y := by
  simp only [poisson, map_smul, smul_mul_assoc, Finset.smul_sum, smul_comm z]

theorem poisson_smul_right (z : ℂ) (x y : Alg odd H) :
    poisson ω x (z • y) = z • poisson ω x y := by
  simp only [poisson, map_smul, mul_smul_comm, Finset.smul_sum, smul_comm z]

/-- The bracket with `x` is the derivative along the Hamiltonian vector field of `x`. -/
theorem poisson_nabla (x y : Alg odd H) :
    poisson ω x y = nabla (fun j => ∑ i, ω i j • del i x) y := by
  simp only [poisson, nabla_apply, Finset.sum_mul, smul_mul_assoc]
  exact Finset.sum_comm

theorem del_poisson (k : Fin H) (x y : Alg odd H) :
    del k (poisson ω x y) = poisson ω (del k x) y + poisson ω x (del k y) := by
  simp only [poisson, map_sum, map_smul, Derivatives.leibniz, smul_add, Finset.sum_add_distrib,
    derivatives_commute odd k]

variable {ω}

theorem homogeneous_poisson {k l : ℕ} {x y : Alg odd H} (hx : Homogeneous odd k x)
    (hy : Homogeneous odd l y) : Homogeneous odd (k + l) (poisson ω x y) :=
  Homogeneous.sum _ fun i _ => Homogeneous.sum _ fun j _ =>
    ((hx.derivative i).mul (hy.derivative j)).smul _

/-- For an odd `x` the bracket `{x,x}` depends only on the antisymmetric part of `ω`. -/
theorem poisson_antisymmetric {x : Alg odd H} (hx : Homogeneous odd 1 x) :
    poisson ω x x = poisson (fun i j => (2 : ℂ)⁻¹ * (ω i j - ω j i)) x x := by
  have h := sum_symmetric (fun i => del i x)
    (fun i j => odd_swap (hx.derivative i) (hx.derivative j))
    (fun i j => algebraMap ℂ _ (ω i j - (2 : ℂ)⁻¹ * (ω i j - ω j i))) (fun i j => by congr 1; ring)
  rw [← sub_eq_zero, ← h]
  simp only [poisson, ← Finset.sum_sub_distrib, ← sub_smul, ← Algebra.commutes, ← Algebra.smul_def]

variable (hω : ∀ i j, ω i j = -ω j i)

include hω

/-- The bracket is graded antisymmetric. -/
theorem poisson_swap {k l : ℕ} {x y : Alg odd H} (hx : Homogeneous odd k x)
    (hy : Homogeneous odd l y) : poisson ω x y = -(-1 : ℂ) ^ (k * l) • poisson ω y x := by
  simp only [poisson, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [homogeneous_commute (hx.derivative j) (hy.derivative i), hω j i, smul_smul, smul_smul]
  congr 1
  ring

variable {x : Alg odd H} (hx : Homogeneous odd 1 x)

include hx

/-- The Jacobi identity for an odd `x`: `{x,{x,y}} = ½ {{x,x},y}`. -/
theorem poisson_jacobi (y : Alg odd H) :
    poisson ω x (poisson ω x y) = (2 : ℂ)⁻¹ • poisson ω (poisson ω x x) y := by
  have hv (j : Fin H) : Homogeneous odd 1 (∑ i, ω i j • del i x) :=
    Homogeneous.sum _ fun i _ => (hx.derivative i).smul _
  have h (i : Fin H) : poisson ω x (del i x) = (2 : ℂ)⁻¹ • del i (poisson ω x x) := by
    rw [del_poisson, poisson_swap hω (hx.derivative i) hx]
    module
  rw [poisson_nabla ω x, poisson_nabla ω x, nabla_nabla hv, poisson_nabla, nabla_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_mul_assoc, Finset.smul_sum, map_sum]
  simp only [map_smul, ← poisson_nabla, h, smul_comm (2 : ℂ)⁻¹]

theorem poisson_self : poisson ω x (poisson ω x x) = 0 := by
  have h := poisson_jacobi hω hx x
  rw [poisson_swap hω (homogeneous_poisson hx hx) hx] at h
  linear_combination (norm := module) (2 / 3 : ℂ) • h

end Poisson

end Operators

section Charge

variable {κ : Type} {o : κ → Bool} (D : MomentumData H T o) {x : Alg (cotangentOdd H T o) H}

theorem charge_del (i : Fin H) (x : Alg (cotangentOdd H T o) H) :
    D.charge (del i x) = del i (D.charge x) := by
  simpa only [iterD_single] using D.charge_iterD (Pi.single i 1) x

theorem charge_odd_mul (hx : Homogeneous _ 1 x) (y : Alg (cotangentOdd H T o) H) :
    D.charge (x * y) = D.charge x * y - x * D.charge y := by
  rw [D.charge_mul, twist_homogeneous 1 hx, mul_one, pow_one, neg_one_smul, neg_mul, sub_eq_add_neg]

section Vector

variable {v : Fin H → Alg (cotangentOdd H T o) H} (hv : ∀ i, Homogeneous _ 1 (v i))

include hv

theorem charge_nabla (x : Alg (cotangentOdd H T o) H) :
    D.charge (nabla v x) = ∑ i, D.charge (v i) * del i x - nabla v (D.charge x) := by
  simp only [nabla_apply, map_sum, charge_odd_mul D (hv _), charge_del, Finset.sum_sub_distrib]

variable (h : ∀ i, D.charge (v i) = nabla v (v i))

include h

/-- If `𝒬 v^i = v(v^i)` and `𝒬 x = v(x)` then `𝒬² x = 0`. -/
theorem charge_square (hx : D.charge x = nabla v x) : D.charge (D.charge x) = 0 := by
  rw [hx, charge_nabla D hv, hx, nabla_nabla hv]
  simp only [h, sub_self]

variable {β : Type} [Fintype β]

/-- The same for `𝒬 x = v(x) + θ x`, if the odd matrix `θ` satisfies `𝒬 θ = v(θ) + θ²`. -/
theorem charge_matter {θ : β → β → Alg (cotangentOdd H T o) H} (hθ : ∀ r q, Homogeneous _ 1 (θ r q))
    (hf : ∀ r q, D.charge (θ r q) = nabla v (θ r q) + ∑ p, θ r p * θ p q)
    {x : β → Alg (cotangentOdd H T o) H}
    (hx : ∀ r, D.charge (x r) = nabla v (x r) + ∑ q, θ r q * x q) (r : β) :
    D.charge (D.charge (x r)) = 0 := by
  have h1 : D.charge (nabla v (x r)) = ∑ q, (θ r q * nabla v (x q) - nabla v (θ r q) * x q) := by
    rw [charge_nabla D hv, hx, map_add, nabla_nabla hv]
    simp only [h, sub_add_cancel_left, map_sum, nabla_mul hv (hθ _ _), ← Finset.sum_neg_distrib,
      neg_sub]
  have h2 : ∑ q, (∑ p, θ r p * θ p q) * x q = ∑ q, θ r q * ∑ p, θ q p * x p := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hx, map_add, h1, map_sum]
  simp only [charge_odd_mul D (hθ _ _), hf, hx, add_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h2]
  abel

theorem charge_jacobian (ρ : Matrix (Fin H) (Fin H) ℂ →ₗ[ℂ] Matrix β β ℂ)
    (hρ : ∀ m n, ρ (m * n - n * m) = ρ m * ρ n - ρ n * ρ m) (r q : β) :
    D.charge (jacobian ρ v r q) =
      nabla v (jacobian ρ v r q) + ∑ p, jacobian ρ v r p * jacobian ρ v p q := by
  rw [jacobian_mul ρ hv hρ, add_comm]
  simp only [jacobian, map_sum, map_smul, charge_del, h, del_nabla, smul_add,
    Finset.sum_add_distrib]

end Vector

section Poisson

variable {ω : Fin H → Fin H → ℂ} (hx : Homogeneous _ 1 x)
  (h : D.charge x = (2 : ℂ)⁻¹ • poisson ω x x)

include hx

theorem charge_poisson (y : Alg (cotangentOdd H T o) H) :
    D.charge (poisson ω x y) = poisson ω (D.charge x) y - poisson ω x (D.charge y) := by
  simp only [poisson, map_sum, map_smul, charge_odd_mul D (hx.derivative _), charge_del, smul_sub,
    Finset.sum_sub_distrib]

include h

/-- If `𝒬 x = ½ {x,x}` then `𝒬² x = 0`. -/
theorem charge_hamiltonian : D.charge (D.charge x) = 0 := by
  have hω (i j : Fin H) : (2 : ℂ)⁻¹ * (ω i j - ω j i) = -((2 : ℂ)⁻¹ * (ω j i - ω i j)) := by ring
  rw [poisson_antisymmetric hx] at h
  rw [h, map_smul, charge_poisson D hx, h, poisson_smul, ← poisson_jacobi hω hx, poisson_smul_right,
    poisson_self hω hx, smul_zero, sub_zero, smul_zero]

/-- If moreover `𝒬 y = {x,y}` then `𝒬² y = 0`. -/
theorem charge_hamiltonian_matter (hω : ∀ i j, ω i j = -ω j i) {y : Alg (cotangentOdd H T o) H}
    (hy : D.charge y = poisson ω x y) : D.charge (D.charge y) = 0 := by
  rw [hy, charge_poisson D hx, h, hy, poisson_jacobi hω hx, poisson_smul, sub_self]

end Poisson

end Charge

section Fields

variable {κ : Type} {o : κ → Bool}

/-- The field `X^a`. -/
abbrev X (a : κ) : Alg (cotangentOdd H T o) H := jet _ (.inl a) 0

/-- The momentum `b_a` of the field `X^a`. -/
abbrev b (a : κ) : Alg (cotangentOdd H T o) H := jet _ (.inr a) 0

theorem base_del (i : Fin H) (a : κ) : del i (X a) ∈ baseJets H T o := by
  rw [del, step]
  exact baseJets_jet a _

theorem base_poisson (ω : Fin H → Fin H → ℂ) (a a' : κ) :
    poisson ω (X a) (X a') ∈ baseJets H T o :=
  sum_mem fun i _ => sum_mem fun j _ =>
    Subalgebra.smul_mem _ (mul_mem (base_del i a) (base_del j a')) _

/-- The density `∑ b_a Q^a` defines a theory if the derivation `𝒬` with `𝒬 X^a = Q^a` has square
zero on the fields `X^a`. -/
theorem consistent_square [Fintype κ] (hT : 1 ≤ T) {Q : κ → Alg (cotangentOdd H T o) H}
    (hb : ∀ a, Q a ∈ baseJets H T o) (hp : ∀ a, Homogeneous _ ((o a).toNat + 1) (Q a))
    (h : ∀ D : MomentumData H T o, (∀ a, D.charge (X a) = Q a) →
      ∀ a, D.charge (D.charge (X a)) = 0) :
    (cotangent H T o).Consistent (∑ a, b a * Q a) := by
  let D : MomentumData H T o := ⟨Q, 0, hb, zero_mem _, hp, Homogeneous.zero⟩
  have hX (a : κ) : D.charge (X a) = Q a := (D.charge_jet a 0).trans (iterD_zero _ _)
  have hc := D.consistent hT (fun a => by rw [← h D hX a, hX]) (by
    change (cotangent H T o).localClass (D.charge 0) = 0
    rw [map_zero, map_zero])
  rwa [show D.density = ∑ a, b a * Q a from add_zero _] at hc

end Fields

section Ghosts

variable {β : Type} {s : β → Bool}

/-- The ghosts `c^i`, which are odd. The other fields have parities `s`. -/
abbrev c (i : Fin H) : Alg (cotangentOdd H T (Sum.elim (fun _ : Fin H => true) s)) H := X (.inl i)

theorem homogeneous_ghost (i : Fin H) : Homogeneous _ 1 (c (T := T) (s := s) i) :=
  homogeneous_jet _ _ _

theorem base_ghost (a : Fin H ⊕ β) :
    nabla c (X a) ∈ baseJets H T (Sum.elim (fun _ : Fin H => true) s) := by
  rw [nabla_apply]
  exact sum_mem fun i _ => mul_mem (baseJets_jet _ _) (base_del i a)

end Ghosts

end VectorFields

open VectorFields

variable {β : Type} [Fintype β] {H T : ℕ}

/-- **Holomorphic vector fields with tensor fields.** The components `c^i` of a vector field are odd
ghosts, with `𝒬 c^j = ∑ c^i ∂_i c^j`. The matter fields `X^r`, of parities `s`, are the components
of a tensor field, whose type is a representation `ρ` of `𝔤𝔩_H` which preserves the parities, and
`𝒬 X = ∑ c^i ∂_i X + ∑ ∂_i c^j ρ(E_ij) X` is its Lie derivative. For example `ρ(m) = m` gives
one-forms and `ρ(m) = -mᵀ` gives vector fields. -/
theorem tensorFields (hT : 1 ≤ T) (s : β → Bool) (ρ : Matrix (Fin H) (Fin H) ℂ →ₗ[ℂ] Matrix β β ℂ)
    (hρ : ∀ m n, ρ (m * n - n * m) = ρ m * ρ n - ρ n * ρ m)
    (hs : ∀ m r q, s r ≠ s q → ρ m r q = 0) :
    (cotangent H T (Sum.elim (fun _ : Fin H => true) s)).Consistent
      (∑ a, b a * ∑ i, c i * del i (X a) + ∑ r, b (.inr r) *
        ∑ q, (∑ i, ∑ j, ρ (Matrix.single i j 1) r q • del i (c j)) * X (.inr q)) := by
  have h := consistent_square (o := Sum.elim (fun _ : Fin H => true) s) hT
    (Q := Sum.elim (fun j => nabla c (c j)) fun r => nabla c (X (.inr r)) +
      ∑ q, jacobian ρ c r q * X (.inr q)) ?_ ?_ ?_
  · rw [Fintype.sum_sum_type] at h ⊢
    simp only [Sum.elim_inl, Sum.elim_inr, mul_add, Finset.sum_add_distrib, ← add_assoc] at h
    exact h
  · rintro (j | r)
    · exact base_ghost _
    · exact add_mem (base_ghost _) (sum_mem fun q _ => mul_mem (sum_mem fun i _ =>
        sum_mem fun j _ => Subalgebra.smul_mem _ (base_del i _) _) (baseJets_jet _ _))
  · rintro (j | r)
    · exact homogeneous_nabla homogeneous_ghost (homogeneous_jet _ _ _)
    · refine (homogeneous_nabla homogeneous_ghost (homogeneous_jet _ _ _)).add
        (Homogeneous.sum _ fun q _ => ?_)
      by_cases h : s r = s q
      · refine ((homogeneous_jacobian ρ homogeneous_ghost r q).mul (homogeneous_jet _ _ _)).congr ?_
        change (-1 : ℂ) ^ (1 + (s q).toNat) = (-1) ^ ((s r).toNat + 1)
        rw [h, add_comm]
      · simp only [jacobian, hs _ r q h, zero_smul, Finset.sum_const_zero, zero_mul]
        exact Homogeneous.zero
  · intro D hD
    have hc (i : Fin H) : D.charge (c i) = nabla c (c i) := hD (.inl i)
    rintro (j | r)
    · exact charge_square D homogeneous_ghost hc (hc j)
    · exact charge_matter D homogeneous_ghost hc (homogeneous_jacobian ρ homogeneous_ghost)
        (charge_jacobian D homogeneous_ghost hc ρ hρ) (x := fun r => X (.inr r))
        (fun r => hD (.inr r)) r

/-- **BF theory of holomorphic vector fields with matter.** The density is `∑ b_a c^i ∂_i X^a`. The
fields `X^a` are the ghosts `c^i`, which are odd, and matter fields of any parities `s`. -/
theorem vectorFields (hT : 1 ≤ T) (s : β → Bool) :
    (cotangent H T (Sum.elim (fun _ : Fin H => true) s)).Consistent
      (∑ a, b a * ∑ i, c i * del i (X a)) := by
  simpa using tensorFields (H := H) hT s 0 (by simp) (by simp)

/-- **Holomorphic vector fields with densities** of any weights `w_r`:
`𝒬 X^r = ∑ c^i ∂_i X^r + w_r (∑ ∂_i c^i) X^r`. For `H = 1` this is `c ∂X^r + w_r (∂c) X^r`. -/
theorem tensorDensities (hT : 1 ≤ T) (s : β → Bool) (w : β → ℂ) :
    (cotangent H T (Sum.elim (fun _ : Fin H => true) s)).Consistent
      (∑ a, b a * ∑ i, c i * del i (X a) +
        ∑ r, b (.inr r) * (w r • (∑ i, del i (c i)) * X (.inr r))) := by
  let ρ : Matrix (Fin H) (Fin H) ℂ →ₗ[ℂ] Matrix β β ℂ :=
    (Matrix.traceLinearMap (Fin H) ℂ ℂ).smulRight (Matrix.diagonal w)
  have h := tensorFields hT s ρ (fun m n => ?_) (fun m r q h => ?_)
  · have he (i j : Fin H) (r q : β) : ρ (Matrix.single i j 1) r q =
        if r = q ∧ i = j then w r else 0 := by
      by_cases h1 : r = q <;> by_cases h2 : i = j <;> simp [ρ, h1, h2]
    simpa [he, ite_and, Finset.smul_sum] using h
  · simp [ρ, Matrix.trace_mul_comm m n, mul_comm, smul_smul]
  · simp [ρ, Matrix.diagonal_apply_ne _ fun h' => h (congrArg s h')]

/-- **BF theory of a Poisson algebra of functions.** One odd field `c` with `𝒬 c = ½ {c,c}`, for the
Poisson bracket of a constant bivector `ω`. Only the antisymmetric part of `ω` enters. -/
theorem hamiltonian (hT : 1 ≤ T) (ω : Fin H → Fin H → ℂ) :
    (cotangent H T fun _ : Unit => true).Consistent
      (b () * (2 : ℂ)⁻¹ • poisson ω (X ()) (X ())) := by
  have hc : Homogeneous (cotangentOdd H T fun _ : Unit => true) 1 (X (H := H) ()) :=
    homogeneous_jet _ _ _
  simpa using consistent_square (o := fun _ : Unit => true) hT
    (Q := fun _ => (2 : ℂ)⁻¹ • poisson ω (X ()) (X ()))
    (fun _ => Subalgebra.smul_mem _ (base_poisson ω _ _) _)
    (fun _ => (homogeneous_poisson hc hc).smul _)
    (fun D hD _ => charge_hamiltonian D hc (hD ()))

/-- **The same with matter fields** `X^r` of any parities `s`, on which the functions act by their
Hamiltonian vector fields: `𝒬 X^r = {c,X^r}`. Here `ω` is assumed to be antisymmetric. -/
theorem hamiltonianMatter (hT : 1 ≤ T) (ω : Fin H → Fin H → ℂ) (hω : ∀ i j, ω i j = -ω j i)
    (s : β → Bool) : (cotangent H T (Sum.elim (fun _ : Unit => true) s)).Consistent
      (b (.inl ()) * (2 : ℂ)⁻¹ • poisson ω (X (.inl ())) (X (.inl ())) +
        ∑ r, b (.inr r) * poisson ω (X (.inl ())) (X (.inr r))) := by
  have hc : Homogeneous (cotangentOdd H T (Sum.elim (fun _ : Unit => true) s)) 1
    (X (H := H) (.inl ())) := homogeneous_jet _ _ _
  have h := consistent_square (o := Sum.elim (fun _ : Unit => true) s) hT
    (Q := Sum.elim (fun _ => (2 : ℂ)⁻¹ • poisson ω (X (.inl ())) (X (.inl ())))
      fun r => poisson ω (X (.inl ())) (X (.inr r))) ?_ ?_ ?_
  · simpa using h
  · rintro (_ | r)
    · exact Subalgebra.smul_mem _ (base_poisson ω _ _) _
    · exact base_poisson ω _ _
  · rintro (_ | r)
    · exact (homogeneous_poisson hc hc).smul _
    · refine (homogeneous_poisson hc (homogeneous_jet _ _ _)).congr ?_
      rw [add_comm]
      rfl
  · intro D hD
    rintro (_ | r)
    · exact charge_hamiltonian D hc (hD (.inl ()))
    · exact charge_hamiltonian_matter D hc (hD (.inl ())) hω (hD (.inr r))

/-- **The Virasoro central term.** With one holomorphic direction and `T` odd, the density
`b c ∂c + k c ∂³c` defines a theory for every `k`, because `𝒬 (c ∂³c) = -∂(c ∂c ∂²c)`. For `T = 1`
it is the theory of the Virasoro Poisson vertex algebra at central charge `24 k`. -/
theorem virasoro {T : ℕ} (hT : Odd T) (k : ℂ) : (cotangent 1 T fun _ : Unit => true).Consistent
    (b () * (X () * del 0 (X ())) + k • (X () * del 0 (del 0 (del 0 (X ()))))) := by
  let A := Alg (cotangentOdd 1 T fun _ : Unit => true) 1
  let c0 : A := X ()
  have h0 : Homogeneous _ 1 c0 := homogeneous_jet _ _ _
  have h1 : Homogeneous _ 1 (del 0 c0) := h0.derivative 0
  have h2 : Homogeneous _ 1 (del 0 (del 0 c0)) := h1.derivative 0
  have h3 : Homogeneous _ 1 (del 0 (del 0 (del 0 c0))) := h2.derivative 0
  have hb (p : Fin 1 → ℕ) := baseJets_jet (H := 1) (T := T) (o := fun _ : Unit => true) () p
  have hb3 : del 0 (del 0 (del 0 c0)) ∈ baseJets 1 T fun _ : Unit => true := by
    simp only [c0, step]
    exact hb _
  let D : MomentumData 1 T (fun _ : Unit => true) :=
    ⟨fun _ => c0 * del 0 c0, k • (c0 * del 0 (del 0 (del 0 c0))),
      fun _ => mul_mem (hb _) (base_del _ _), Subalgebra.smul_mem _ (mul_mem (hb _) hb3) _,
      fun _ => h0.mul h1, ((h0.mul h3).congr (by
        rw [(odd_one.add_odd hT).neg_one_pow]; norm_num)).smul _⟩
  have hc : D.charge c0 = c0 * del 0 c0 := (D.charge_jet () 0).trans (iterD_zero _ _)
  have hn (x : A) : nabla (fun _ : Fin 1 => c0) x = c0 * del 0 x := by
    rw [nabla_apply, Fin.sum_univ_one]
  have hs {x : A} (hx : Homogeneous _ 1 x) : x * x = 0 := by
    linear_combination (norm := module) (2 : ℂ)⁻¹ • odd_swap hx hx
  have hw : D.charge (c0 * del 0 (del 0 (del 0 c0))) =
      -del 0 (c0 * del 0 c0 * del 0 (del 0 c0)) := by
    have hl (x y : A) : del 0 (x * y) = del 0 x * y + x * del 0 y := Derivatives.leibniz _ _ _ _
    have h4 : c0 * (c0 * del 0 (del 0 (del 0 (del 0 c0)))) = 0 := by
      rw [← mul_assoc, hs h0, zero_mul]
    have h5 : del 0 c0 * (del 0 c0 * del 0 (del 0 c0)) = 0 := by rw [← mul_assoc, hs h1, zero_mul]
    rw [charge_odd_mul D h0]
    simp only [charge_del, hc, hl, map_add, mul_add, hs h2, odd_swap h3 h1, mul_neg, mul_assoc, h4,
      h5, mul_zero, add_zero]
    abel
  have hd := D.consistent hT.pos (fun _ => by
    change D.charge (c0 * del 0 c0) = 0
    rw [← hc]
    exact charge_square D (v := fun _ => c0) (fun _ => h0) (fun _ => by rw [hn, hc])
      (by rw [hn, hc])) (by
    change (cotangent 1 T _).localClass (D.charge (k • _)) = 0
    rw [map_smul, hw, map_smul, map_neg, PairingData.localClass_derivative, neg_zero, smul_zero])
  simpa [D, MomentumData.density] using hd

end HTProof.Pairing.Examples
end
