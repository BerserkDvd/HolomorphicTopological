module

public import HTProof.Examples.GaugeTheory
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Gauge theories with a cubic Chern–Simons term

Layer D, statement D6 of `SPEC.md`. Let `L` be a finite-dimensional complex Lie algebra with basis
`b_a` and `V` a finite-dimensional representation. The fields are those of `GaugeTheory.lean`: odd
ghosts `c^a`, even matter fields `X^i` and their momenta. Let `P` be a symmetric invariant trilinear
form on `L`, and `∂_z`, `∂_w` two holomorphic derivatives. The density (`CubicLevel.cubic`)

  `W = ∑ P(b_p, b_q, b_r) c^p ∂_z c^q ∂_w c^r`

is odd. It changes its sign when `z` and `w` are exchanged, because `P` is symmetric, so it is zero
for `z = w`. Its BRST variation is a total derivative (`CubicLevel.charge_cubic`):

  `𝒬 W = - (∂_z P([c, c], c, ∂_w c) - ∂_w P([c, c], c, ∂_z c)) / 8`.

So if `H+T` is odd and there is a topological direction, the density `½ b[c, c] + b[c, X] + W`
defines a theory (`gauge_cubic`). For a representation `ρ` of `L` by matrices the symmetrized trace
`P(x, y, z) = k tr(ρ(x) (ρ(y) ρ(z) + ρ(z) ρ(y)))` is symmetric and invariant, so there is a theory
for every level `k` (`gauge_cubic_trace`).

For `(H,T) = (2,1)` and without matter (`gauge_cubic_pure`) this is the BF theory of the minimal
twist of five-dimensional `N=1` super Yang–Mills theory with the deformation `⟨Λ, A ∂A ∂A⟩`,
`Λ = P`, of Zeng (arXiv:2607.09486, equation (6.27)). The term has the form of a cubic Chern–Simons
term. No supersymmetric origin of it is known there, and none is claimed here. For `H = 2` the
density `W` corresponds, up to a factor, to the local cocycle `θ(α, ∂α, ∂α)` on complex surfaces of
Gwilliam–Williams (arXiv:1810.06534, section "A special class of cocycles") with `θ = P`. It defines
the higher Kac–Moody algebras of Faonte–Hennion–Kapranov (arXiv:1701.01368).

In the proof both sides of the formula for `𝒬 W` are equal to `- ½ P([c, c], ∂_z c, ∂_w c)`, because
`P` is invariant on `A ⊗ L` for an algebra `A` (`CubicLevel.cubicForm_invariant`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator GaugeTheory

namespace CubicLevel

section Form

variable {A α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Ring A] [Algebra ℂ A]

/-- Exchange the last two arguments when their components commute up to a sign. -/
theorem trilin_swap_right (k : α → β → γ → ℂ) {ε : ℂ} (x : α → A) {y : β → A} {z : γ → A}
    (h : ∀ q r, y q * z r = ε • (z r * y q)) :
    trilin k x y z = ε • trilin (fun p r q => k p q r) x z y := by
  simp only [trilin, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc, h, mul_smul_comm, smul_comm ε]

/-- A twisted derivation of a trilinear expression. -/
theorem derivation_trilin (f : A →ₗ[ℂ] A) (σ : A →ₐ[ℂ] A)
    (hf : ∀ u v, f (u * v) = f u * v + σ u * f v) (k : α → β → γ → ℂ) {ε δ : ℂ} {x : α → A}
    {y : β → A} (hx : ∀ p, σ (x p) = ε • x p) (hy : ∀ q, σ (y q) = δ • y q) (z : γ → A) :
    f (trilin k x y z) = trilin k (fun p => f (x p)) y z + ε • trilin k x (fun q => f (y q)) z +
      (ε * δ) • trilin k x y fun r => f (z r) := by
  simp only [trilin, map_sum, map_smul, hf, map_mul, hx, hy, add_mul, smul_add,
    Finset.sum_add_distrib, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_comm ε, smul_smul,
    mul_comm]

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Module.Basis α ℂ L)
  (P : L →ₗ[ℂ] L →ₗ[ℂ] L →ₗ[ℂ] ℂ)

/-- A trilinear form on `L`, extended to `A ⊗ L` by
`P(x, y, z) = ∑ P(b_p, b_q, b_r) x^p y^q z^r`. -/
abbrev cubicForm (x y z : α → A) : A := trilin (fun p q r => P (b p) (b q) (b r)) x y z

theorem cubicForm_smul (ε : ℂ) (x y z : α → A) :
    cubicForm b P (fun p => ε • x p) y z = ε • cubicForm b P x y z := by
  simp only [trilin, Finset.smul_sum, smul_mul_assoc, smul_comm ε]

/-- The value on a bracket, in components. -/
theorem cubicForm_bracket (u x y z : α → A) : cubicForm b P (GaugeTheory.bracket b b u x) y z =
    ∑ a, ∑ p, ∑ q, ∑ r, P ⁅b a, b p⁆ (b q) (b r) • (u a * x p * y q * z r) := by
  have h (a p q r : α) := sum_coord b ((P.flip (b q)).flip (b r)) ⁅b a, b p⁆
  simp only [LinearMap.flip_apply] at h
  have h' : cubicForm b P (GaugeTheory.bracket b b u x) y z =
      bilin (fun i (s : α × α) => P (b i) (b s.1) (b s.2)) (GaugeTheory.bracket b b u x)
        fun s => y s.1 * z s.2 := by
    change _ = ∑ i, ∑ s : α × α, _
    simp only [trilin, Fintype.sum_prod_type, mul_assoc]
  rw [h', bilin_left]
  simp only [trilin, Fintype.sum_prod_type, mul_assoc, h]

variable {b P} (h₁ : ∀ x y z, P x y z = P y x z) (h₂ : ∀ x y z, P x y z = P x z y)
  (hP : ∀ u x y z : L, P ⁅u, x⁆ y z + P x ⁅u, y⁆ z + P x y ⁅u, z⁆ = 0)

include h₁ in
theorem cubicForm_swap {ε : ℂ} {x y : α → A} (z : α → A)
    (h : ∀ p q, x p * y q = ε • (y q * x p)) : cubicForm b P x y z = ε • cubicForm b P y x z := by
  rw [cubicForm, trilin_swap _ z h]
  simp only [h₁ (b _) (b _)]

include h₂ in
theorem cubicForm_swap_right {ε : ℂ} (x : α → A) {y z : α → A}
    (h : ∀ q r, y q * z r = ε • (z r * y q)) : cubicForm b P x y z = ε • cubicForm b P x z y := by
  rw [cubicForm, trilin_swap_right _ x h]
  simp only [h₂ (b _) (b _) (b _)]

include h₁ h₂ hP in
/-- A symmetric invariant form on `L` is invariant on `A ⊗ L`:
`P([u, x], y, z) - P([u, y], x, z) + P([u, z], x, y) = 0` if `x`, `y` and `z` anticommute. -/
theorem cubicForm_invariant (u : α → A) {x y z : α → A}
    (hxy : ∀ p q, y q * x p = (-1 : ℂ) • (x p * y q))
    (hxz : ∀ p r, z r * x p = (-1 : ℂ) • (x p * z r))
    (hyz : ∀ q r, z r * y q = (-1 : ℂ) • (y q * z r)) :
    cubicForm b P (GaugeTheory.bracket b b u x) y z -
      cubicForm b P (GaugeTheory.bracket b b u y) x z +
        cubicForm b P (GaugeTheory.bracket b b u z) x y = 0 := by
  have h (a p q r : α) : P ⁅b a, b p⁆ (b q) (b r) + P ⁅b a, b q⁆ (b p) (b r) +
      P ⁅b a, b r⁆ (b p) (b q) = 0 := by
    rw [← hP (b a) (b p) (b q) (b r), h₁ (b p), h₂ (b p) (b q), h₁ (b p)]
  have hy : cubicForm b P (GaugeTheory.bracket b b u y) x z =
      ∑ a, ∑ p, ∑ q, ∑ r, -P ⁅b a, b q⁆ (b p) (b r) • (u a * x p * y q * z r) := by
    rw [cubicForm_bracket]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans ?_
    simp only [mul_assoc (u a), hxy, smul_mul_assoc, mul_smul_comm, smul_smul, mul_neg_one]
  have hz : cubicForm b P (GaugeTheory.bracket b b u z) x y =
      ∑ a, ∑ p, ∑ q, ∑ r, P ⁅b a, b r⁆ (b p) (b q) • (u a * x p * y q * z r) := by
    have h' (a p q r : α) : u a * z r * x p * y q = u a * x p * y q * z r := by
      rw [mul_assoc (u a), hxz, mul_smul_comm, smul_mul_assoc, ← mul_assoc, mul_assoc _ (z r), hyz,
        mul_smul_comm, smul_smul, neg_one_mul, neg_neg, one_smul, ← mul_assoc]
    simp only [cubicForm_bracket, h']
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm_cycle.symm
  rw [cubicForm_bracket, hy, hz]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← sub_smul, ← add_smul,
    sub_neg_eq_add, h, zero_smul, Finset.sum_const_zero]

end Form

section Derivatives

variable {ι α : Type} [Fintype α] {odd : ι → Bool} {H : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {b : Module.Basis α ℂ L} {P : L →ₗ[ℂ] L →ₗ[ℂ] L →ₗ[ℂ] ℂ} {c : α → Alg odd H} (z w : Fin H)

/-- The derivative `∂_z` of an element of `A ⊗ L`, in components. -/
abbrev del (c : α → Alg odd H) (p : α) : Alg odd H := (derivatives odd H).D z (c p)

variable (hc : ∀ p, Homogeneous odd 1 (c p))

include hc

/-- `∂[c, c] = 2 [c, ∂c]` for an odd element `c`. -/
theorem derivative_square (i : α) : (derivatives odd H).D z (GaugeTheory.bracket b b c c i) =
    (2 : ℂ) • GaugeTheory.bracket b b c (del z c) i := by
  have h := derivation_bilin ((derivatives odd H).D z) (AlgHom.id ℂ _)
    ((derivatives odd H).leibniz z) (fun p q => b.repr ⁅b p, b q⁆ i)
    (fun p => (one_smul ℂ (c p)).symm) c
  linear_combination (norm := module)
    h + bracket_swap b (fun p q => anticommute ((hc p).derivative z) (hc q)) i

/-- `∂ P([c, c], c, y) = 2 P([c, ∂c], c, y) + P([c, c], ∂c, y) + P([c, c], c, ∂y)` for an odd
element `c`. -/
theorem derivative_cubicForm (y : α → Alg odd H) :
    (derivatives odd H).D z (cubicForm b P (GaugeTheory.bracket b b c c) c y) =
      (2 : ℂ) • cubicForm b P (GaugeTheory.bracket b b c (del z c)) c y +
        cubicForm b P (GaugeTheory.bracket b b c c) (del z c) y +
          cubicForm b P (GaugeTheory.bracket b b c c) c (del z y) := by
  have h (x : Alg odd H) : AlgHom.id ℂ (Alg odd H) x = (1 : ℂ) • x := (one_smul ℂ x).symm
  refine (derivation_trilin ((derivatives odd H).D z) (AlgHom.id ℂ _)
    ((derivatives odd H).leibniz z) _ (fun _ => h _) (fun _ => h _) y).trans ?_
  simp only [derivative_square z hc, cubicForm_smul, mul_one, one_smul]

variable (h₁ : ∀ x y z, P x y z = P y x z) (h₂ : ∀ x y z, P x y z = P x z y)
  (hP : ∀ u x y z : L, P ⁅u, x⁆ y z + P x ⁅u, y⁆ z + P x y ⁅u, z⁆ = 0)

include h₁ h₂ hP

/-- The invariance of `P` for an odd element `c` and its derivatives,
`P([c, c], ∂_z c, ∂_w c) = P([c, ∂_z c], c, ∂_w c) - P([c, ∂_w c], c, ∂_z c)`. -/
theorem cubicForm_odd : cubicForm b P (GaugeTheory.bracket b b c c) (del z c) (del w c) =
    cubicForm b P (GaugeTheory.bracket b b c (del z c)) c (del w c) -
      cubicForm b P (GaugeTheory.bracket b b c (del w c)) c (del z c) := by
  have hz (p : α) := (hc p).derivative z
  have hw (p : α) := (hc p).derivative w
  linear_combination (norm := module) cubicForm_invariant (b := b) h₁ h₂ hP c
    (fun p q => anticommute (hz q) (hc p)) (fun p q => anticommute (hw q) (hc p))
      fun p q => anticommute (hw q) (hz p)

/-- `∂_z P([c, c], c, ∂_w c) - ∂_w P([c, c], c, ∂_z c) = 4 P([c, c], ∂_z c, ∂_w c)` for an odd
element `c`. -/
theorem cubicForm_total :
    (derivatives odd H).D z (cubicForm b P (GaugeTheory.bracket b b c c) c (del w c)) -
      (derivatives odd H).D w (cubicForm b P (GaugeTheory.bracket b b c c) c (del z c)) =
        (4 : ℂ) • cubicForm b P (GaugeTheory.bracket b b c c) (del z c) (del w c) := by
  have h := cubicForm_swap_right (b := b) h₂ (GaugeTheory.bracket b b c c)
    fun p q => anticommute ((hc p).derivative w) ((hc q).derivative z)
  have h' : del w (del z c) = del z (del w c) := funext fun p => derivatives_commute odd w z (c p)
  rw [derivative_cubicForm z hc, derivative_cubicForm w hc, h, h']
  linear_combination (norm := module) (-2 : ℂ) • cubicForm_odd (b := b) z w hc h₁ h₂ hP

end Derivatives

section Charge

variable {H T : ℕ} {α β : Type} [Fintype α] {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] (b : Module.Basis α ℂ L)
  (P : L →ₗ[ℂ] L →ₗ[ℂ] L →ₗ[ℂ] ℂ) (z w : Fin H)

/-- The cubic Chern–Simons term `∑ P(b_p, b_q, b_r) c^p ∂_z c^q ∂_w c^r`. -/
def cubic : Alg (cotangentOdd H T (parity α β)) H :=
  ∑ p, ∑ q, ∑ r, P (b p) (b q) (b r) •
    (ghost p * (derivatives _ H).D z (ghost q) * (derivatives _ H).D w (ghost r))

theorem cubic_base : cubic b P z w ∈ baseJets H T (parity α β) := by
  have h (z : Fin H) (q : α) : (derivatives _ H).D z (ghost q) ∈ baseJets H T (parity α β) := by
    rw [ghost, step]
    exact baseJets_jet _ _
  exact sum_mem fun p _ => sum_mem fun q _ => sum_mem fun r _ =>
    Subalgebra.smul_mem _ (mul_mem (mul_mem (ghost_base p) (h z q)) (h w r)) _

theorem cubic_odd : Homogeneous (cotangentOdd H T (parity α β)) 3 (cubic b P z w) :=
  Homogeneous.sum _ fun p _ => Homogeneous.sum _ fun q _ => Homogeneous.sum _ fun r _ =>
    (((ghost_odd p).mul ((ghost_odd q).derivative z)).mul ((ghost_odd r).derivative w)).smul _

variable [Fintype β] {b P} (e : Module.Basis β ℂ V) (h₁ : ∀ x y z, P x y z = P y x z)
  (h₂ : ∀ x y z, P x y z = P x z y)
  (hP : ∀ u x y z : L, P ⁅u, x⁆ y z + P x ⁅u, y⁆ z + P x y ⁅u, z⁆ = 0)

include h₁ h₂ hP

/-- The BRST variation of the cubic Chern–Simons term is a total derivative,
`𝒬 W = - (∂_z P([c, c], c, ∂_w c) - ∂_w P([c, c], c, ∂_z c)) / 8`. -/
theorem charge_cubic : charge b e (H := H) (T := T) (cubic b P z w) =
    (-8 : ℂ)⁻¹ • ((derivatives _ H).D z
        (cubicForm b P (GaugeTheory.bracket b b ghost ghost) ghost (del w ghost)) -
      (derivatives _ H).D w
        (cubicForm b P (GaugeTheory.bracket b b ghost ghost) ghost (del z ghost))) := by
  have hc := ghost_odd (H := H) (T := T) (α := α) (β := β)
  have ht {x : Alg (cotangentOdd H T (parity α β)) H} (hx : Homogeneous _ 1 x) :
      twist _ 1 x = (-1 : ℂ) • x := by simpa using twist_homogeneous 1 hx
  have hd (z : Fin H) (q : α) : charge b e (H := H) (T := T) ((derivatives _ H).D z (ghost q)) =
      GaugeTheory.bracket b b ghost (del z ghost) q := by
    rw [charge_derivative, charge_ghost, map_smul, derivative_square z hc, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have he (z : Fin H) (q : α) (x : Alg (cotangentOdd H T (parity α β)) H) :=
    even_central even_two (bilin_homogeneous (fun p r => b.repr ⁅b p, b r⁆ q) hc
      fun p => (hc p).derivative z) x
  have h₃ := cubicForm_swap (b := b) h₁ (del w ghost) fun p q => he z q (ghost p)
  have h₄ := cubicForm_swap_right (b := b) h₂ ghost fun p q => he w q (del z ghost p)
  have h₅ := cubicForm_swap (b := b) h₁ (del z ghost) fun p q => he w q (ghost p)
  rw [cubicForm_total z w hc h₁ h₂ hP]
  refine (derivation_trilin (charge b e) (twist _ 1) (charge_mul b e) _ (fun p => ht (hc p))
    (fun p => ht ((hc p).derivative z)) _).trans ?_
  simp only [charge_ghost, hd, cubicForm_smul]
  linear_combination (norm := module) cubicForm_odd (b := b) z w hc h₁ h₂ hP - h₃ + h₄ + h₅

end Charge

section Trace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n L : Type*} [Fintype n] [DecidableEq n] [LieRing L] [LieAlgebra ℂ L]
  (ρ : L →ₗ⁅ℂ⁆ Matrix n n ℂ) (k : ℂ)

/-- The symmetrized trace `k tr(ρ(x) (ρ(y) ρ(z) + ρ(z) ρ(y)))` of a representation by matrices. -/
def symmetrizedTrace : L →ₗ[ℂ] L →ₗ[ℂ] L →ₗ[ℂ] ℂ where
  toFun x := LinearMap.mk₂ ℂ (fun y z => k * (ρ x * (ρ y * ρ z + ρ z * ρ y)).trace)
    (fun _ _ _ => by simp only [map_add, add_mul, mul_add, Matrix.trace_add]; ring)
    (fun _ _ _ => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add,
      Matrix.trace_smul, smul_eq_mul, mul_left_comm])
    (fun _ _ _ => by simp only [map_add, add_mul, mul_add, Matrix.trace_add]; ring)
    (fun _ _ _ => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add,
      Matrix.trace_smul, smul_eq_mul, mul_left_comm])
  map_add' _ _ := LinearMap.ext₂ fun _ _ => by
    simp only [map_add, add_mul, Matrix.trace_add, mul_add, LinearMap.mk₂_apply,
      LinearMap.add_apply]
    ring
  map_smul' _ _ := LinearMap.ext₂ fun _ _ => by
    simp only [map_smul, smul_mul_assoc, Matrix.trace_smul, LinearMap.mk₂_apply,
      LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm]

theorem symmetrizedTrace_apply (x y z : L) : symmetrizedTrace ρ k x y z =
    k * (ρ x * (ρ y * ρ z + ρ z * ρ y)).trace := rfl

theorem symmetrizedTrace_swap (x y z : L) :
    symmetrizedTrace ρ k x y z = symmetrizedTrace ρ k y x z := by
  have h := Matrix.trace_mul_comm (ρ x) (ρ y * ρ z)
  have h' := Matrix.trace_mul_comm (ρ y) (ρ x * ρ z)
  simp only [symmetrizedTrace_apply, mul_add, Matrix.trace_add, mul_assoc] at h h' ⊢
  linear_combination k * h - k * h'

theorem symmetrizedTrace_swap_right (x y z : L) :
    symmetrizedTrace ρ k x y z = symmetrizedTrace ρ k x z y := by
  rw [symmetrizedTrace_apply, symmetrizedTrace_apply, add_comm]

theorem symmetrizedTrace_invariant (u x y z : L) : symmetrizedTrace ρ k ⁅u, x⁆ y z +
    symmetrizedTrace ρ k x ⁅u, y⁆ z + symmetrizedTrace ρ k x y ⁅u, z⁆ = 0 := by
  have h := Matrix.trace_mul_comm (ρ u) (ρ x * (ρ y * ρ z))
  have h' := Matrix.trace_mul_comm (ρ u) (ρ x * (ρ z * ρ y))
  simp only [symmetrizedTrace_apply, LieHom.map_lie, Ring.lie_def, mul_add, mul_sub, sub_mul,
    Matrix.trace_add, Matrix.trace_sub, mul_assoc] at h h' ⊢
  linear_combination k * h + k * h'

end Trace

end CubicLevel

open CubicLevel

variable {H T : ℕ} {α β : Type} [Fintype α] [Fintype β] {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V)

/-- **Gauge theories with a cubic Chern–Simons term.** If `H+T` is odd and there is a topological
direction, the density `½ b[c, c] + b[c, X] + ∑ P(b_p, b_q, b_r) c^p ∂_z c^q ∂_w c^r` defines a
theory, for every symmetric invariant trilinear form `P` on `L` and all holomorphic directions `z`
and `w`. -/
theorem gauge_cubic (hT : 1 ≤ T) (ho : Odd (H + T)) {P : L →ₗ[ℂ] L →ₗ[ℂ] L →ₗ[ℂ] ℂ}
    (h₁ : ∀ x y z, P x y z = P y x z) (h₂ : ∀ x y z, P x y z = P x z y)
    (hP : ∀ u x y z : L, P ⁅u, x⁆ y z + P x ⁅u, y⁆ z + P x y ⁅u, z⁆ = 0) (z w : Fin H) :
    (cotangent H T (parity α β)).Consistent (density b e (cubic b P z w)) := by
  refine (gauge_iff b e hT (cubic_base b P z w) ((cubic_odd b P z w).congr ?_)).mpr ?_
  · rw [ho.neg_one_pow, Odd.neg_one_pow (by decide)]
  · rw [charge_cubic z w e h₁ h₂ hP, map_smul, map_sub, PairingData.localClass_derivative,
      PairingData.localClass_derivative, sub_zero, smul_zero]

/-- The same without matter in dimension `(H,T) = (2,1)`: the density
`½ b[c, c] + ∑ P(b_p, b_q, b_r) c^p ∂_1 c^q ∂_2 c^r` of five-dimensional gauge theory with
Chern–Simons level `P` defines a theory. -/
theorem gauge_cubic_pure {P : L →ₗ[ℂ] L →ₗ[ℂ] L →ₗ[ℂ] ℂ} (h₁ : ∀ x y z, P x y z = P y x z)
    (h₂ : ∀ x y z, P x y z = P x z y)
    (hP : ∀ u x y z : L, P ⁅u, x⁆ y z + P x ⁅u, y⁆ z + P x y ⁅u, z⁆ = 0) :
    (cotangent 2 1 (parity α Empty)).Consistent
      (∑ a, antighost a * (2 : ℂ)⁻¹ • ∑ p, ∑ q, b.repr ⁅b p, b q⁆ a • (ghost p * ghost q) +
        cubic b P 0 1) := by
  have h := gauge_cubic (β := Empty) b (Module.Basis.empty (⊥ : LieSubmodule ℂ L L)) le_rfl
    (by decide : Odd (2 + 1)) h₁ h₂ hP 0 1
  rwa [density, Fintype.sum_empty (ι := Empty), add_zero] at h

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Every level.** Let `ρ` be a representation of `L` by matrices, for instance the identity of
`gl_n` or the inclusion of `sl_n`. With the form `P(x, y, z) = k tr(ρ(x) (ρ(y) ρ(z) + ρ(z) ρ(y)))`
the density of `gauge_cubic` defines a theory for every complex number `k`. -/
theorem gauge_cubic_trace (hT : 1 ≤ T) (ho : Odd (H + T)) {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : L →ₗ⁅ℂ⁆ Matrix n n ℂ) (k : ℂ) (z w : Fin H) :
    (cotangent H T (parity α β)).Consistent (density b e (cubic b (symmetrizedTrace ρ k) z w)) :=
  gauge_cubic b e hT ho (symmetrizedTrace_swap ρ k) (symmetrizedTrace_swap_right ρ k)
    (symmetrizedTrace_invariant ρ k) z w

end HTProof.Pairing.Examples
end
