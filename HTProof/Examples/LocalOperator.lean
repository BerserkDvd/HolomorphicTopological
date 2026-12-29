module

public import HTProof.Examples.CubicLevel
public import HTProof.Examples.GhostOperators
public import HTProof.Examples.HolomorphicGaugeExact

/-!
# Interactions on a defect without fields of its own, and local operators at a point

Layer D, statements D8 and D9 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^(t+s)` with a density `F`. The
defect `ℂ^h × ℝ^t`, for example a point, has no fields of its own. Let `O` be a density on it, a
polynomial in the bulk fields and all their holomorphic derivatives, of the parity of `h+t`. The
densities `F` in the bulk and `O` on the defect define a theory if over every parameter algebra, for
all even `x` and `y` in its ideal, the couplings `F ⊗ x` and `O ⊗ y` define a perturbative theory
(`Oriented.Consistent`). If `F` is fixed, we say that `O` defines a theory. Total derivatives along
the defect and constants in `O` drop out of the coupling. At a point there are no total derivatives,
so there an interaction is a local operator up to a constant.

The density `F` generates an odd derivation `{F, ·}` of the operators, which commutes with the
derivatives and has the values `{F, φ^i} = ∑_j ⟨φ^j, φ^i⟩ E_j F`. Here `E_j` is the variational
derivative. Let `F` define a theory in the bulk. Let there be at least two topological directions
normal to the defect, or let `F` be linear in the momenta and `O` contain no momenta. Then by
`DefectPoint.lean` an even operator `O` at a point defines a theory if and only if `{F, O} = 0`. On
other defects `{F, O}` has to be a total derivative along the defect, up to a constant. This file
applies the criterion to densities which are linear in the momenta and to gauge theories. Poisson
sigma models are in `PoissonOperators.lean`, and theories of Chern–Simons type in
`ChernSimonsGhosts.lean`.

**Gauge theories**, with the density `F = ½ b[c, c] + b[c, X] + W`, for every density `W` in the
jets of `c` and `X` for which `F` defines a theory. Such `W` are in `GaugeTheory.lean`,
`CubicLevel.lean` and `HolomorphicGaugeExact.lean`. On operators in the jets of `c` and `X` the
derivation `{F, ·}` is the BRST charge with `𝒬 c = ½ [c, c]` and `𝒬 X = [c, X]`.

* An even operator `O` in the jets of `c` and `X` at a point defines a theory if and only if
  `𝒬 O = 0` (`gauge_point`, and `gauge_operator` for any defect). Products and derivatives of such
  operators define theories too (`momentum_mul`, `momentum_derivative`).
* If `O` contains only `X` and the first derivatives `∂_z c`, the condition is the invariance under
  constant gauge transformations (`gauge_invariant`).
* On a defect of even dimension, for example at a point, a polynomial `f(X)` defines a theory if and
  only if it is invariant (`gauge_function`). So for `X` in the adjoint representation and a
  representation `ρ` the traces `tr ρ(X)^k` define theories. These are in `TraceOperators.lean`.
* In the same dimensions `K(∂_z c, ∂_w c)` defines a theory for every invariant form `K`
  (`gauge_bilinear`). An example is `κ(∂_1 c, ∂_2 c)` for a semisimple Lie algebra with Killing form
  `κ` and `(H,T) = (2,0)` (`superYangMills_bilinear`).
* In the same dimensions `½ ω(c, c)`, with an antisymmetric form `ω` on `L`, defines a theory if and
  only if `ω([x, y], z) + ω([y, z], x) + ω([z, x], y) = 0`, that is, if `ω` is a cocycle
  (`gauge_twoForm`).
* On a defect of odd dimension, for example a line, `λ(c)` defines a theory if and only if the
  linear form `λ` vanishes on `[L, L]` (`gauge_character`). The density `B(c, [c, c])` always does,
  for an invariant form `B` (`gauge_threeForm`), for example on `ℝ^3`.

**Meaning.** Let the defect be a point, and let `y² = 0`. Then `O ⊗ y` is a deformation to first
order by an operator at this point. The condition is that `O` is annihilated by the part of the
vector field on the defect which is linear in the coupling there. This part is the BRST differential
of the interacting theory on the local operators at the point, modulo constants. For the `O` above
it is `{F, ·}`, up to a factor (`Oriented.defectEta_tree`), without corrections from loops. For even
`O` the variation `{F, O}` is odd and has no constant term. So the condition is that `O` is closed,
and not only up to a constant. One pair `x`, `y` with `x y ≠ 0` is enough to see this
(`isTheory_point` in `GhostOperators.lean`).

For `(H,T) = (2,0)` the bulk is the holomorphic twist of four-dimensional `N=1` gauge theory. The
first derivatives `∂_z c` correspond to the gauginos. For simple `L` the operator `κ(∂_1 c, ∂_2 c)`
is a multiple of the gaugino bilinear `C_0`. The chiral operators give the invariant polynomials
`f(X)`, modulo multiples of the derivatives of the superpotential
(Budzik–Gaiotto–Kulp–Williams–Wu–Yu, arXiv:2306.01039, sections "Local Operators" and "Twisted
SQCD"). In that paper local operators do not contain ghosts without derivatives. Interactions on a
point can contain them, and so can the `O` in the theorems here. For a line `λ(c)` is an abelian
Wilson line. These identifications are not formalized.

**Not covered.** Operators with momenta, if there is at most one topological direction normal to the
defect. Then other graphs can join the bulk to the defect. For `(H,T) = (2,0)` graphs with loops
correct the charge (Budzik–Gaiotto–Kulp–Williams–Wu–Yu, section "Loop Corrections"). Odd operators
at a point, with odd parameters. Whether a closed operator is of the form `{F, O'}`. Several
defects, and products of operators at different points.

**Sources.** The two conditions define the local BRST cohomologies (Barnich–Brandt–Henneaux,
hep-th/0002245, section 2.3). For the BRST operator on the local operators of a deformed theory see
Gaiotto–Kulp–Wu (arXiv:2403.13049, section "BRST Symmetry and Local Operators"). Observables from
cocycles in topological theories are in Mnev (arXiv:1212.5751, section 6.1).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Operator.PairingData Defect Defect.Oriented GaugeTheory Coefficients MvPolynomial
open TensorProduct
open scoped Classical

namespace LocalOperator

section Momentum

variable {κ : Type} [Fintype κ] {q : κ → Bool} {h t r s : ℕ}

omit [Fintype κ] in
/-- The operators without momenta are closed under the holomorphic derivatives. -/
theorem base_iterD {H T : ℕ} (n : Fin H → ℕ) {x : Alg (cotangentOdd H T q) H}
    (hx : x ∈ baseJets H T q) : iterD _ n x ∈ baseJets H T q := by
  have h1 (c : Fin H) {x : Alg (cotangentOdd H T q) H} (hx : x ∈ baseJets H T q) :
      (derivatives _ H).D c x ∈ baseJets H T q := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨_, ⟨a, rfl⟩, p, rfl⟩ := hx
      rw [step]
      exact baseJets_jet _ _
    | algebraMap z =>
      rw [derivative_scalar]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivatives.leibniz]
      exact add_mem (mul_mem hx hy') (mul_mem hx' hy)
  induction n using orders_induction with
  | zero => rwa [iterD_zero]
  | step n c ih =>
    rw [iterD_step]
    exact h1 c ih

/-- **Densities without momenta on a defect without fields of its own.** Let the density
`∑ b_a Q^a + W` define a theory in the bulk, and let `O` be a polynomial in the jets of the fields
`X^a`. Then `O` on the defect `ℂ^h × ℝ^t` defines a theory if and only if `𝒬 O` is a total
derivative along the defect, up to a constant. -/
theorem momentum_operator {M : MomentumData (h+r) (t+s) q} (hc : 0 < r+s)
    (hB : (cotangent (h+r) (t+s) q).Consistent M.density)
    {O : Alg (cotangentOdd (h+r) (t+s) q) (h+r)} (hO : O ∈ baseJets (h+r) (t+s) q)
    (hp : Homogeneous _ (h+t) O) :
    Oriented.Consistent (cotangent (h+r) (t+s) q) M.density (restrictOp _ O) ↔
      (labels (cotangent (h+r) (t+s) q).odd h t r).localClass
        (restrictOp (cotangent (h+r) (t+s) q) (M.charge O)) = 0 := by
  rw [consistent_iff hc hB.compatible hB.homogeneous (restrictOp_homogeneous _ hp)
    (.inr ⟨_, charged_density M hO⟩), and_iff_right hB, bulkCharge_restrict,
    Intrinsic.evolution_density M hc hB.homogeneous hO]

section Point

variable {M : MomentumData (0+r) (t+s) q} (ht : Even t) (hc : 0 < r+s)
  (hB : (cotangent (0+r) (t+s) q).Consistent M.density)

include ht hc hB

/-- **Local operators without momenta.** An even operator `O` in the jets of the fields `X^a` at a
point, or such a density on a defect `ℝ^t` with `t` even, defines a theory if and only if
`𝒬 O = 0`. -/
theorem momentum_point {O : Alg (cotangentOdd (0+r) (t+s) q) (0+r)}
    (hO : O ∈ baseJets (0+r) (t+s) q) (hp : Homogeneous _ 0 O) :
    Oriented.Consistent (cotangent (0+r) (t+s) q) M.density (restrictOp _ O) ↔
      M.charge O = 0 := by
  rw [consistent_point ht hc hB.compatible hB.homogeneous
    (hp.congr (by rw [pow_zero, zero_add, ht.neg_one_pow])) (.inr ⟨_, charged_density M hO⟩),
    and_iff_right hB, Intrinsic.evolution_density M hc hB.homogeneous hO]

/-- **Products.** If two local operators as in `momentum_point` define theories, so does their
product. -/
theorem momentum_mul {O O' : Alg (cotangentOdd (0+r) (t+s) q) (0+r)}
    (hO : O ∈ baseJets (0+r) (t+s) q) (hp : Homogeneous _ 0 O)
    (hO' : O' ∈ baseJets (0+r) (t+s) q) (hp' : Homogeneous _ 0 O')
    (h1 : Oriented.Consistent (cotangent (0+r) (t+s) q) M.density (restrictOp _ O))
    (h2 : Oriented.Consistent (cotangent (0+r) (t+s) q) M.density (restrictOp _ O')) :
    Oriented.Consistent (cotangent (0+r) (t+s) q) M.density (restrictOp _ (O * O')) := by
  rw [momentum_point ht hc hB hO hp] at h1
  rw [momentum_point ht hc hB hO' hp'] at h2
  rw [momentum_point ht hc hB (mul_mem hO hO') (hp.mul hp'), M.charge_mul, h1, h2, zero_mul,
    mul_zero, add_zero]

/-- **Derivatives.** If a local operator as in `momentum_point` defines a theory, so do its
holomorphic derivatives. -/
theorem momentum_derivative {O : Alg (cotangentOdd (0+r) (t+s) q) (0+r)}
    (hO : O ∈ baseJets (0+r) (t+s) q) (hp : Homogeneous _ 0 O)
    (h1 : Oriented.Consistent (cotangent (0+r) (t+s) q) M.density (restrictOp _ O))
    (n : Fin (0+r) → ℕ) :
    Oriented.Consistent (cotangent (0+r) (t+s) q) M.density (restrictOp _ (iterD _ n O)) := by
  rw [momentum_point ht hc hB hO hp] at h1
  rw [momentum_point ht hc hB (base_iterD n hO) (hp.iterD n), M.charge_iterD, h1, map_zero]

end Point

end Momentum

section Gauge

variable {α β : Type} [Fintype α] [Fintype β] {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V)

omit [Fintype β] in
/-- A sum `∑ c^a P_a(X)` is a total derivative, up to a constant, only if all `P_a` are zero. -/
theorem gauge_class {H T : ℕ} {P : α → MvPolynomial β ℂ}
    (h : (cotangent H T (parity α β)).localClass
      (∑ a, ghost a * GaugeTheory.polynomial (P a)) = 0) : ∀ a, P a = 0 :=
  (class_linear_zero_iff (cotangent H T (parity α β)) (g := fun a => .inl (.inl a))
    (fun _ => rfl) (Sum.inl_injective.comp Sum.inl_injective) (x := fun j => .inl (.inr j))
    (fun _ => rfl) (Sum.inl_injective.comp Sum.inr_injective) P).mp h

/-- **Local operators in a gauge theory.** Let `½ b[c, c] + b[c, X] + W` define a theory in the
bulk. An even operator `O` in the jets of the ghosts and the matter fields at a point, or such a
density on a defect `ℝ^t` with `t` even, defines a theory if and only if `𝒬 O = 0`. (With ghosts
without derivatives `O` is an interaction on the point, but not a local operator of the gauge
theory.) -/
theorem gauge_point {t r s : ℕ} (ht : Even t) (hc : 0 < r+s)
    {W O : Alg (cotangentOdd (0+r) (t+s) (parity α β)) (0+r)}
    (hW : W ∈ baseJets (0+r) (t+s) (parity α β))
    (hB : (cotangent (0+r) (t+s) (parity α β)).Consistent (density b e W))
    (hO : O ∈ baseJets (0+r) (t+s) (parity α β)) (hp : Homogeneous _ 0 O) :
    Oriented.Consistent (cotangent (0+r) (t+s) (parity α β)) (density b e W) (restrictOp _ O) ↔
      GaugeTheory.charge b e O = 0 := by
  have hB' := hB
  rw [← density_data b e hW (extra_parity b e hB)] at hB' ⊢
  exact momentum_point ht hc hB' hO hp

variable {h t r s : ℕ} (hc : 0 < r+s) {W : Alg (cotangentOdd (h+r) (t+s) (parity α β)) (h+r)}
  (hW : W ∈ baseJets (h+r) (t+s) (parity α β))
  (hB : (cotangent (h+r) (t+s) (parity α β)).Consistent (density b e W))

include hW hB

/-- The fields `c^a` of a gauge theory are ghosts. -/
theorem gauge_ghosts :
    Ghosts (cotangent (h+r) (t+s) (parity α β)) (density b e W) b fun a => .inl (.inl a) where
  injective := Sum.inl_injective.comp Sum.inl_injective
  odd _ := rfl
  variation a := by
    rw [← density_data b e hW (extra_parity b e hB)]
    exact Intrinsic.fieldVariation_density _ _

/-- Operators in the jets of `c` and `X` satisfy the hypothesis of `Oriented.consistent_iff`. -/
theorem gauge_charged {O : Alg (cotangentOdd (h+r) (t+s) (parity α β)) (h+r)}
    (hO : O ∈ baseJets (h+r) (t+s) (parity α β)) :
    Charged (cotangent (h+r) (t+s) (parity α β)) (density b e W)
      (restrictOp (cotangent (h+r) (t+s) (parity α β)) (t := t) O) fun i => i.isRight = true := by
  rw [← density_data b e hW (extra_parity b e hB)]
  exact charged_density _ hO

include hc

/-- **Densities on a defect in a gauge theory.** Let `½ b[c, c] + b[c, X] + W` define a theory in
the bulk. A density `O` in the jets of the ghosts and the matter fields on the defect
`ℂ^h × ℝ^t`, without fields of its own, defines a theory if and only if `𝒬 O` is a total derivative
along the defect, up to a constant. -/
theorem gauge_operator {O : Alg (cotangentOdd (h+r) (t+s) (parity α β)) (h+r)}
    (hO : O ∈ baseJets (h+r) (t+s) (parity α β)) (hp : Homogeneous _ (h+t) O) :
    Oriented.Consistent (cotangent (h+r) (t+s) (parity α β)) (density b e W) (restrictOp _ O) ↔
      (labels (cotangent (h+r) (t+s) (parity α β)).odd h t r).localClass
        (restrictOp (cotangent (h+r) (t+s) (parity α β)) (GaugeTheory.charge b e O)) = 0 := by
  have hB' := hB
  rw [← density_data b e hW (extra_parity b e hB)] at hB' ⊢
  exact momentum_operator hc hB' hO hp

/-- **Functions of the matter fields.** On a defect of even dimension without fields of its own, for
example at a point, a polynomial `f(X)` defines a theory if and only if it is invariant. -/
theorem gauge_function (hp : Even (h+t)) (f : MvPolynomial β ℂ) :
    Oriented.Consistent (cotangent (h+r) (t+s) (parity α β)) (density b e W)
        (restrictOp _ (GaugeTheory.polynomial f)) ↔
      ∀ a, ∑ i, (∑ j, C (e.repr ⁅b a, e j⁆ i) * X j) * pderiv i f = 0 := by
  rw [gauge_operator b e hc hW hB (polynomial_base f)
    ((polynomial_even f).congr (by rw [pow_zero, hp.neg_one_pow])), charge_function]
  refine ⟨fun h0 => gauge_class (class_bulk h0), fun h0 => ?_⟩
  simp only [h0, map_zero, mul_zero, Finset.sum_const_zero]

/-- **Two-forms of the ghosts.** Let `ω` be an antisymmetric form on `L`. On a defect of even
dimension without fields of its own, for example at a point, the density `½ ∑ ω(b_p, b_q) c^p c^q`
defines a theory if and only if `ω` is a cocycle of `L`. -/
theorem gauge_twoForm (hp : Even (h+t)) {ω : LinearMap.BilinForm ℂ L}
    (hω : ∀ x y, ω x y = -ω y x) :
    Oriented.Consistent (cotangent (h+r) (t+s) (parity α β)) (density b e W)
        (restrictOp _ ((2 : ℂ)⁻¹ • ∑ p, ∑ q, ω (b p) (b q) • (ghost p * ghost q))) ↔
      ∀ x y z, ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0 :=
  (gauge_ghosts b e hW hB).twoForm_iff hc hB hp hω (.inr ⟨_, gauge_charged b e hW hB
    (Subalgebra.smul_mem _ (bilin_mem _ _ fun p q _ => ⟨ghost_base p, ghost_base q⟩) _)⟩)

/-- **Characters.** On a defect of odd dimension without fields of its own, for example a line, the
density `λ(c) = ∑ λ(b_a) c^a` defines a theory if and only if `λ` vanishes on `[L, L]`. -/
theorem gauge_character (hp : Odd (h+t)) (l : L →ₗ[ℂ] ℂ) :
    Oriented.Consistent (cotangent (h+r) (t+s) (parity α β)) (density b e W)
        (restrictOp _ (∑ a, l (b a) • ghost a)) ↔ ∀ x y : L, l ⁅x, y⁆ = 0 :=
  (gauge_ghosts b e hW hB).linear_iff hc hB hp l (.inr ⟨_, gauge_charged b e hW hB
    (sum_mem fun a _ => Subalgebra.smul_mem _ (ghost_base a) _)⟩)

/-- **The cubic form of the ghosts.** On a defect of odd dimension without fields of its own, for
example `ℝ^3`, the density `B(c, [c, c])` defines a theory for every invariant form `B` on `L`. -/
theorem gauge_threeForm (hp : Odd (h+t)) {B : LinearMap.BilinForm ℂ L}
    (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) :
    Oriented.Consistent (cotangent (h+r) (t+s) (parity α β)) (density b e W)
      (restrictOp _ (form b B ghost (GaugeTheory.bracket b b ghost ghost))) :=
  (gauge_ghosts b e hW hB).threeForm hc hB hp hi (.inr ⟨_, gauge_charged b e hW hB
    (bilin_mem _ _ fun p _ _ => ⟨ghost_base p,
      bilin_mem _ _ fun u v _ => ⟨ghost_base u, ghost_base v⟩⟩)⟩)

/-- **Bilinears of the derivatives of the ghosts.** On a defect of even dimension without fields of
its own, for example at a point, the density `K(∂_z c, ∂_w c)` defines a theory for every invariant
form `K` on `L` and all holomorphic directions `z` and `w` of the bulk. -/
theorem gauge_bilinear (hp : Even (h+t)) (z w : Fin (h+r)) {K : LinearMap.BilinForm ℂ L}
    (hK : ∀ x y u, K ⁅x, y⁆ u = K x ⁅y, u⁆) :
    Oriented.Consistent (cotangent (h+r) (t+s) (parity α β)) (density b e W)
      (restrictOp _ (∑ p, ∑ q, K (b p) (b q) •
        ((derivatives _ _).D z (ghost p) * (derivatives _ _).D w (ghost q)))) := by
  have h1 (z : Fin (h+r)) (p : α) :
      (derivatives _ _).D z (ghost p) ∈ baseJets (h+r) (t+s) (parity α β) := by
    rw [ghost, step]
    exact baseJets_jet _ _
  exact (gauge_ghosts b e hW hB).bilinear hc hB hp z w hK (.inr ⟨_, gauge_charged b e hW hB
    (bilin_mem _ _ fun p q _ => ⟨h1 z p, h1 w q⟩)⟩)

end Gauge

section Invariance

variable {H T : ℕ} {α β : Type} [Fintype α] [Fintype β] {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V)

/-- The action of `b_a ∈ L` on the operators without momenta by constant gauge transformations: the
even derivation which commutes with the holomorphic derivatives and has the values
`c^p ↦ [b_a, c]^p` and `X^i ↦ [b_a, X]^i`. It is extended by zero to the momenta. -/
def constantGauge (a : α) : Alg (cotangentOdd H T (parity α β)) H →ₗ[ℂ]
    Alg (cotangentOdd H T (parity α β)) H :=
  (cotangent H T (parity α β)).evolution (k := 0) (Sum.elim (Sum.elim
    (fun p => ∑ q, b.repr ⁅b a, b q⁆ p • ghost q) fun i => ∑ j, e.repr ⁅b a, e j⁆ i • matter j)
      fun _ => 0) (by
    rintro ((p | i) | i)
    · exact Homogeneous.sum _ fun q _ => (ghost_odd q).smul _
    · exact Homogeneous.sum _ fun j _ => (matter_even j).smul _
    · exact Homogeneous.zero)

theorem constantGauge_matter (a : α) (i : β) : constantGauge b e a (matter i) =
    ∑ j, e.repr ⁅b a, e j⁆ i • (matter j : Alg (cotangentOdd H T (parity α β)) H) :=
  (evolution_jet _ _ _ _ _).trans (iterD_zero _ _)

theorem constantGauge_derivative (a : α) (z : Fin H) (p : α) :
    constantGauge b e a ((derivatives _ H).D z (ghost p)) = ∑ q, b.repr ⁅b a, b q⁆ p •
      (derivatives (cotangentOdd H T (parity α β)) H).D z (ghost q) := by
  have h1 : constantGauge b e a (ghost p) = ∑ q, b.repr ⁅b a, b q⁆ p •
      (ghost q : Alg (cotangentOdd H T (parity α β)) H) :=
    (evolution_jet _ _ _ _ _).trans (iterD_zero _ _)
  rw [← iterD_single, constantGauge, evolution_iterD, ← constantGauge, h1, iterD_single, map_sum]
  simp only [map_smul]

theorem constantGauge_mul (a : α) (x y : Alg (cotangentOdd H T (parity α β)) H) :
    constantGauge b e a (x * y) = constantGauge b e a x * y + x * constantGauge b e a y := by
  refine (evolution_mul _ _ _ _ _).trans ?_
  rw [twist_zero]
  rfl

theorem constantGauge_scalar (a : α) (z : ℂ) :
    constantGauge b e a (algebraMap ℂ (Alg (cotangentOdd H T (parity α β)) H) z) = 0 :=
  evolution_scalar _ _ _ _

variable (H T α β) in
/-- The operators in the matter fields `X^i` and the first derivatives `∂_z c^p` of the ghosts. -/
def covariantFields : Subalgebra ℂ (Alg (cotangentOdd H T (parity α β)) H) :=
  Algebra.adjoin ℂ (Set.range matter ∪
    Set.range fun q : Fin H × α => (derivatives _ H).D q.1 (ghost q.2))

/-- On the operators in `X` and `∂_z c` the BRST charge is `𝒬 = ∑ c^a b_a`. -/
theorem charge_covariant {O : Alg (cotangentOdd H T (parity α β)) H}
    (hO : O ∈ covariantFields H T α β) :
    GaugeTheory.charge b e O = ∑ a, ghost a * constantGauge b e a O := by
  induction hO using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨⟨z, p⟩, rfl⟩
    · simp only [charge_matter, bilin, constantGauge_matter, Finset.mul_sum, mul_smul_comm]
    · rw [charge_derivative, charge_ghost, map_smul, CubicLevel.derivative_square z ghost_odd,
        smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      simp only [bilin, constantGauge_derivative, Finset.mul_sum, mul_smul_comm]
  | algebraMap z =>
    simp only [constantGauge_scalar, mul_zero, Finset.sum_const_zero]
    exact MomentumData.charge_scalar _ z
  | add x y _ _ hx hy => simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]
  | mul x y _ _ hx hy =>
    have h1 (a : α) : twist _ 1 x * ghost a = ghost a * x := (homogeneous_move (ghost_odd a) x).symm
    simp only [GaugeTheory.charge_mul, hx, hy, constantGauge_mul, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [← mul_assoc, h1, mul_assoc]

theorem constantGauge_mem (a : α) {O : Alg (cotangentOdd H T (parity α β)) H}
    (hO : O ∈ covariantFields H T α β) : constantGauge b e a O ∈ covariantFields H T α β := by
  induction hO using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨⟨z, p⟩, rfl⟩
    · rw [constantGauge_matter]
      exact sum_mem fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)) _
    · rw [constantGauge_derivative]
      exact sum_mem fun q _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Or.inr ⟨(z, q), rfl⟩)) _
  | algebraMap z =>
    rw [constantGauge_scalar]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [constantGauge_mul]
    exact add_mem (mul_mem hx hy') (mul_mem hx' hy)

omit [Fintype α] [Fintype β] in
/-- The operators in `X` and `∂_z c` do not contain the ghosts without derivatives. -/
theorem partial_covariant (a : α) {O : Alg (cotangentOdd H T (parity α β)) H}
    (hO : O ∈ covariantFields H T α β) : Operator.partialJet _ (.inl (.inl a)) 0 O = 0 := by
  induction hO using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨⟨z, p⟩, rfl⟩
    · exact (partialJet_jet _ _ _ _ _).trans (ite_eq_right fun h => by simp at h)
    · change Operator.partialJet _ _ 0
        ((derivatives (cotangentOdd H T (parity α β)) H).D z (jet _ (.inl (.inl p)) 0)) = 0
      rw [step, partialJet_jet]
      exact ite_eq_right fun h => by simpa using congrFun h.2 z
  | algebraMap z => exact partialJet_scalar _ _ _ _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [partialJet_mul, hx, hy, zero_mul, mul_zero, add_zero]

/-- An operator `O` in `X` and `∂_z c` is annihilated by the BRST charge if and only if it is
invariant under constant gauge transformations. -/
theorem charge_eq_zero_iff {O : Alg (cotangentOdd H T (parity α β)) H}
    (hO : O ∈ covariantFields H T α β) :
    GaugeTheory.charge b e O = 0 ↔ ∀ a, constantGauge b e a O = 0 := by
  rw [charge_covariant b e hO]
  refine ⟨fun h0 a => ?_, fun h0 => by simp only [h0, mul_zero, Finset.sum_const_zero]⟩
  have h1 := partial_odd (cotangent H T (parity α β)) (c := fun a => .inl (.inl a))
    (Sum.inl_injective.comp Sum.inl_injective) (fun _ => rfl) a 0 fun a => constantGauge b e a O
  have h2 (q : α) : Operator.partialJet (cotangentOdd H T (parity α β)) (.inl (.inl a)) 0
      (constantGauge b e q O) = 0 := partial_covariant a (constantGauge_mem b e q hO)
  simp only [h2, mul_zero, Finset.sum_const_zero, sub_zero, ↓reduceIte] at h1
  exact h1.symm.trans ((congrArg _ h0).trans (map_zero _))

/-- **Gauge-invariant local operators.** Let `½ b[c, c] + b[c, X] + W` define a theory in the bulk.
An even operator in the matter fields `X` and the first derivatives `∂_z c` of the ghosts at a
point, or such a density on a defect `ℝ^t` with `t` even, defines a theory if and only if it is
invariant under constant gauge transformations. -/
theorem gauge_invariant {t r s : ℕ} (ht : Even t) (hc : 0 < r+s)
    {W O : Alg (cotangentOdd (0+r) (t+s) (parity α β)) (0+r)}
    (hW : W ∈ baseJets (0+r) (t+s) (parity α β))
    (hB : (cotangent (0+r) (t+s) (parity α β)).Consistent (density b e W))
    (hO : O ∈ covariantFields (0+r) (t+s) α β) (hp : Homogeneous _ 0 O) :
    Oriented.Consistent (cotangent (0+r) (t+s) (parity α β)) (density b e W) (restrictOp _ O) ↔
      ∀ a, constantGauge b e a O = 0 := by
  have h1 : covariantFields (0+r) (t+s) α β ≤ baseJets (0+r) (t+s) (parity α β) := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨i, rfl⟩ | ⟨⟨z, p⟩, rfl⟩)
    · exact matter_base i
    · change (derivatives _ _).D z (ghost p) ∈ _
      rw [ghost, step]
      exact baseJets_jet _ _
  rw [gauge_point b e ht hc hW hB (h1 hO) hp, charge_eq_zero_iff b e hO]

end Invariance

section SuperYangMills

variable {α : Type} [Fintype α] {L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Module.Basis α ℂ L)

/-- **The gaugino bilinear.** Let `L` be a Lie algebra with nondegenerate Killing form `κ`, that is,
a semisimple one. The bulk is the holomorphic gauge theory `½ b[c, c]` on `ℂ^2`
(`superYangMills`). The operator `κ(∂_1 c, ∂_2 c)` at a point defines a theory. -/
theorem superYangMills_bilinear [LieAlgebra.IsKilling ℂ L] : Oriented.Consistent (h := 0) (t := 0)
    (r := 2) (s := 0) (cotangent 2 0 (parity α Empty))
    (∑ a, antighost a * (2 : ℂ)⁻¹ • ∑ p, ∑ q, b.repr ⁅b p, b q⁆ a • (ghost p * ghost q))
    (restrictOp (h := 0) (t := 0) (r := 2) (s := 0) (cotangent 2 0 (parity α Empty))
      (∑ p, ∑ q, killingForm ℂ L (b p) (b q) •
        ((derivatives _ 2).D 0 (ghost p) * (derivatives _ 2).D 1 (ghost q)))) := by
  have h1 := superYangMills (H := 2) b two_pos even_two
  have h2 : density b (Module.Basis.empty (⊥ : LieSubmodule ℂ L L)) 0 =
      (∑ a, antighost a * (2 : ℂ)⁻¹ • ∑ p, ∑ q, b.repr ⁅b p, b q⁆ a • (ghost p * ghost q) :
        Alg (cotangentOdd 2 0 (parity α Empty)) 2) := by
    rw [density, Fintype.sum_empty (ι := Empty), add_zero, add_zero]
  rw [← h2] at h1 ⊢
  exact gauge_bilinear (h := 0) (t := 0) (r := 2) (s := 0) b _ (by omega) (zero_mem _) h1 Even.zero
    0 1 (LieModule.traceForm_apply_lie_apply ℂ L L)

end SuperYangMills

end LocalOperator

end HTProof.Pairing.Examples
end
