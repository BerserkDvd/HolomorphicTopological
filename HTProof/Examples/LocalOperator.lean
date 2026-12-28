module

public import HTProof.Examples.ChernSimons
public import HTProof.Examples.Coefficients
public import HTProof.Examples.CubicLevel
public import HTProof.Examples.DefectPoint
public import HTProof.Examples.HolomorphicGaugeExact
public import HTProof.Examples.PoissonSigma
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Matrix.StdBasis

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
applies the criterion to three kinds of bulk theories.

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
  representation `ρ` the traces `tr ρ(X)^k` define theories (`gauge_trace`). At a point in the
  theory of `gl_n` with `W = 0`, `X` in the adjoint representation and `s ≥ 1` these are the
  operators `tr X^k` (`gl_trace`). A matrix element `X^{ij}` with `i ≠ j` does not define a theory
  there (`gl_entry`).
* In the same dimensions `K(∂_z c, ∂_w c)` defines a theory for every invariant form `K`
  (`gauge_bilinear`). An example is `κ(∂_1 c, ∂_2 c)` for a semisimple Lie algebra with Killing form
  `κ` and `(H,T) = (2,0)` (`superYangMills_bilinear`).
* In the same dimensions `½ ω(c, c)`, with an antisymmetric form `ω` on `L`, defines a theory if and
  only if `ω([x, y], z) + ω([y, z], x) + ω([z, x], y) = 0`, that is, if `ω` is a cocycle
  (`gauge_twoForm`). At a point in the same theory of `gl_n` the density `tr(c) c^{ij}` with
  `i ≠ j` does not define a theory (`gl_twoForm`).
* On a defect of odd dimension, for example a line, `λ(c)` defines a theory if and only if the
  linear form `λ` vanishes on `[L, L]` (`gauge_character`). The density `B(c, [c, c])` always does,
  for an invariant form `B` (`gauge_threeForm`), for example on `ℝ^3`.

**Poisson sigma models** of `PoissonSigma.lean`, with `F = ½ ∑ π^{ij}(X) η_i η_j + w(X)`, where `π`
is an antisymmetric matrix of polynomials, and with `H+T` even. Let the defect have even dimension
and at least two topological directions normal to it. Then `F` and `f(X)` define a theory if and
only if `π` is a Poisson bivector and `w` and `f` are Casimir functions, `{f, X^i} = 0` for all `i`
(`poisson_function`, and `poisson_plane` for a point in `ℝ^2`). For the linear bracket of a Lie
algebra these are the invariant polynomials (`poisson_invariant`, `poisson_quadratic`), for a
symplectic vector space only the constants (`poisson_symplectic`).

**Theories of Chern–Simons type** of `ChernSimons.lean`, with `F = (1/6) B([c, c], c)`, for at least
two topological directions normal to the defect. As in gauge theory `𝒬 c = ½ [c, c]`. So `𝒬` does
not depend on `B`. An even operator `O` at a point defines a theory if and only if `𝒬 O = 0`
(`chernSimons_point`, and `chernSimons_operator` for any defect). For `½ ω(c, c)`, `λ(c)` and the
cubic density of an invariant form the results are the same as in gauge theory
(`chernSimons_twoForm`, `chernSimons_character`, `chernSimons_threeForm`).

**Meaning.** Let the defect be a point, and let `y² = 0`. Then `O ⊗ y` is a deformation to first
order by an operator at this point. The condition is that `O` is annihilated by the part of the
vector field on the defect which is linear in the coupling there. This part is the BRST differential
of the interacting theory on the local operators at the point, modulo constants. For the `O` above
it is `{F, ·}`, up to a factor (`Oriented.defectEta_tree`), without corrections from loops. For even
`O` the variation `{F, O}` is odd and has no constant term. So the condition is that `O` is closed,
and not only up to a constant. One pair `x`, `y` with `x y ≠ 0` is enough to see this
(`isTheory_point`).

For `(H,T) = (2,0)` the bulk is the holomorphic twist of four-dimensional `N=1` gauge theory. The
first derivatives `∂_z c` correspond to the gauginos. For simple `L` the operator `κ(∂_1 c, ∂_2 c)`
is a multiple of the gaugino bilinear `C_0`. The chiral operators give the invariant polynomials
`f(X)`, modulo multiples of the derivatives of the superpotential (arXiv:2306.01039, sections
"Local Operators" and "Twisted SQCD"). In that paper local operators do not contain ghosts without
derivatives. Interactions on a point can contain them, and so can the `O` in the theorems here. For
a line `λ(c)` is an abelian Wilson line. These identifications are not formalized.

**Not covered.** Operators with momenta, and theories of Chern–Simons type, if there is at most one
topological direction normal to the defect. Then other graphs can join the bulk to the defect. For
`(H,T) = (2,0)` graphs with loops correct the charge (arXiv:2306.01039, section "Loop
Corrections"). Odd operators at a point, with odd parameters. Whether a closed operator is of the
form `{F, O'}`. Several defects, and products of operators at different points.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Operator.PairingData Defect Defect.Oriented GaugeTheory Coefficients MvPolynomial
open TensorProduct
open Defect.Intrinsic (fieldVariation fieldVariation_parity)
open scoped Classical

namespace LocalOperator

section Coupling

variable {ι : Type} [Fintype ι] {h t r s : ℕ} {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)
  {x y : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hy : y ∈ P.ideal) (hy' : P.parity y = y)

/-- **The condition on one pair of couplings.** Let `F` define a theory in the bulk, and let `s ≥
2`, or let the condition `Charged` on the letters hold, so that only graphs with a single edge join
the bulk to the defect in the vector field. For given even parameters `x`, `y` with `x y ≠ 0` the
couplings `F ⊗ x` in the bulk and `E ⊗ y` on the defect define a theory if and only if the charge of
`F` applied to `E` is a total derivative along the defect, up to a constant. -/
theorem isTheory_iff_class {G : PairingData ι (h+r) (t+s)} {F : Alg G.odd (h+r)}
    {E : Alg (labels G.odd h t r).odd h} (hc : 0 < r+s) (hB : G.Consistent F)
    (hE : Homogeneous (labels G.odd h t r).odd (h+t) E) (hm : 2 ≤ s ∨ ∃ b, Charged G F E b)
    (hxy : x * y ≠ 0) : IsTheory (P := P) (G.coupling P hB.homogeneous hx hx')
      ((labels G.odd h t r).coupling P hE hy hy') ↔
        (labels G.odd h t r).localClass (bulkCharge G hc hB.homogeneous E) = 0 := by
  have h1 := defectEta_tree G P hB.compatible hc hB.homogeneous hE hm hx hx' hy hy'
  have h2 : Intrinsic.bulkEta hB.compatible (dim_pos hc) (G.coupling P hB.homogeneous hx hx') = 0 :=
    (consistent_iff_bulkEta (dim_pos hc) hB.compatible hB.homogeneous).mp hB R P x hx hx'
  refine ((isTheory_iff hB.compatible hc).trans (and_iff_right h2)).trans
    ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0] at h1
    have h3 := (smul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (by norm_num))
    exact HolomorphicGauge.zero_of_tmul hxy h3
  · rw [h0, zero_tmul, smul_zero] at h1
    exact Subtype.ext h1

/-- **Local operators to first order.** Let `F` define a theory in the bulk, and let `O` be an even
operator of the bulk at a point, or an even density on a defect `ℝ^t` with `t` even. Let `s ≥ 2`, or
let the condition `Charged` on the letters hold, so that only graphs with a single edge join the
bulk to the defect in the vector field. For given even parameters `x`, `y` with `x y ≠ 0` the
couplings `F ⊗ x` and `O ⊗ y` define a theory if and only if `{F, O} = 0`. Here `y² = 0` is allowed.
-/
theorem isTheory_point {G : PairingData ι (0+r) (t+s)} {F O : Alg G.odd (0+r)} (ht : Even t)
    (hc : 0 < r+s) (hB : G.Consistent F) (hO : Homogeneous G.odd (0+t) O)
    (hm : 2 ≤ s ∨ ∃ b, Charged G F (restrictOp G O) b) (hxy : x * y ≠ 0) :
    IsTheory (P := P) (G.coupling P hB.homogeneous hx hx')
      ((labels G.odd 0 t r).coupling P (restrictOp_homogeneous G hO) hy hy') ↔
        G.evolution (fieldVariation G F) (fieldVariation_parity G hc hB.homogeneous) O = 0 := by
  have h1 : Homogeneous (labels G.odd 0 t r).odd (0+t+1)
      (bulkCharge G hc hB.homogeneous (restrictOp G O)) :=
    derivation_homogeneous _ _ _ _ (restrictOp_homogeneous G hO)
  rw [isTheory_iff_class P hx hx' hy hy' hc hB (restrictOp_homogeneous G hO) hm hxy,
    localClass_odd _ (by rw [zero_add]; exact ht.add_one) h1, bulkCharge_restrict,
    map_eq_zero_iff _ (restrictOp_injective G)]

end Coupling

section Restriction

variable {ι : Type} {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)}

theorem restrict_derivative (c : Fin h) (x : Alg G.odd (h+r)) :
    restrictOp G (t := t) ((derivatives G.odd (h+r)).D (Fin.castAdd r c) x) =
      (derivatives _ h).D c (restrictOp G x) := by
  have h0 : (Fin.append 0 0 : Fin (h+r) → ℕ) = 0 := append_parts 0
  have h1 := restrictOp_iterD G (t := t) (Pi.single c 1) 0 x
  rwa [← Intrinsic.single_castAdd, iterD_single, iterD_single, h0, iterD_zero] at h1

/-- A total derivative along the defect is a total derivative in the bulk. -/
theorem class_bulk {x : Alg G.odd (h+r)}
    (hx : (labels G.odd h t r).localClass (restrictOp G x) = 0) : G.localClass x = 0 := by
  let e := restrictEquiv G (t := t)
  have h1 := PairingData.localClass_detect (labels G.odd h t r)
    (G.localClass ∘ₗ e.symm.toLinearMap) (fun c y => ?_) ?_ hx
  · exact (congrArg G.localClass (e.symm_apply_apply x)).symm.trans h1
  · obtain ⟨y, rfl⟩ := e.surjective y
    refine (congrArg _ (restrict_derivative c y).symm).trans ?_
    exact (congrArg G.localClass (e.symm_apply_apply _)).trans (G.localClass_derivative _ _)
  · refine (congrArg G.localClass (map_one e.symm)).trans ?_
    simpa using G.localClass_scalar 1

end Restriction

section Ghosts

variable {ι α : Type} [Fintype ι] [Fintype α] {h t r s : ℕ} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L]

/-- The bulk fields `c^a` for some labels `c`, without derivatives. -/
abbrev letters (G : PairingData ι (h+r) (t+s)) (c : α → ι) (a : α) : Alg G.odd (h+r) :=
  jet G.odd (c a) 0

/-- **Ghosts** of a Lie algebra `L` with a basis `b_a` in a bulk theory with density `F`: odd fields
`c^a` with the variations `{F, c^a} = ½ [c, c]^a`. -/
structure Ghosts (G : PairingData ι (h+r) (t+s)) (F : Alg G.odd (h+r)) (b : Module.Basis α ℂ L)
    (c : α → ι) : Prop where
  injective : Function.Injective c
  odd : ∀ a, G.odd (c a) = true
  variation : ∀ a, fieldVariation G F (c a) =
    (2 : ℂ)⁻¹ • GaugeTheory.bracket b b (letters G c) (letters G c) a

namespace Ghosts

variable {G : PairingData ι (h+r) (t+s)} {F : Alg G.odd (h+r)} {b : Module.Basis α ℂ L}
  {c : α → ι} (hg : Ghosts G F b c)

include hg

theorem letter_odd (a : α) : Homogeneous G.odd 1 (letters G c a) := by
  have h1 := homogeneous_jet G.odd (c a) (0 : Fin (h+r) → ℕ)
  rwa [hg.odd] at h1

theorem square_even (a : α) :
    Homogeneous G.odd 2 (GaugeTheory.bracket b b (letters G c) (letters G c) a) :=
  bilin_homogeneous _ hg.letter_odd hg.letter_odd

theorem square_central (p q : α) :
    letters G c p * GaugeTheory.bracket b b (letters G c) (letters G c) q =
      (1 : ℂ) • (GaugeTheory.bracket b b (letters G c) (letters G c) q * letters G c p) :=
  even_central even_two (hg.square_even q) _

section Variation

variable (hc : 0 < r+s) (hF : Homogeneous G.odd (h+r+(t+s)) F)

theorem charge_letter (a : α) :
    G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF) (letters G c a) =
      (2 : ℂ)⁻¹ • GaugeTheory.bracket b b (letters G c) (letters G c) a := by
  rw [evolution_jet, iterD_zero, hg.variation]

theorem charge_bilin {γ : Type} [Fintype γ] (k : α → γ → ℂ) (y : γ → Alg G.odd (h+r)) :
    G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF) (bilin k (letters G c) y) =
      (2 : ℂ)⁻¹ • bilin k (GaugeTheory.bracket b b (letters G c) (letters G c)) y -
        bilin k (letters G c) fun q =>
          G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF) (y q) := by
  rw [derivation_bilin _ (twist G.odd 1) (evolution_mul G _ _) k (ε := -1) fun p => by
    simpa using twist_homogeneous 1 (hg.letter_odd p), neg_one_smul, ← sub_eq_add_neg]
  simp only [hg.charge_letter hc hF, bilin_smul_left]

/-- `{F, λ(c)} = ½ λ([c, c])` for a linear form `λ` on `L`. -/
theorem charge_linear (l : L →ₗ[ℂ] ℂ) :
    G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF)
      (∑ a, l (b a) • letters G c a) =
    (2 : ℂ)⁻¹ • bilin (fun p q => l ⁅b p, b q⁆) (letters G c) (letters G c) := by
  simp only [map_sum, map_smul, hg.charge_letter hc hF, bilin, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [← sum_coord b l ⁅b p, b q⁆, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `{F, ½ ω(c, c)} = ½ ω([c, c], c)` for an antisymmetric form `ω` on `L`. -/
theorem charge_twoForm {ω : LinearMap.BilinForm ℂ L} (hω : ∀ x y, ω x y = -ω y x) :
    G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF)
      ((2 : ℂ)⁻¹ • form b ω (letters G c) (letters G c)) =
    (2 : ℂ)⁻¹ • trilin (fun p q r => ω ⁅b p, b q⁆ (b r)) (letters G c) (letters G c)
      (letters G c) := by
  have h1 : (fun q p => ω (b p) (b q)) = fun q p => -ω (b q) (b p) := funext₂ fun _ _ => hω _ _
  have h2 : form b ω (letters G c) (GaugeTheory.bracket b b (letters G c) (letters G c)) =
      -form b ω (GaugeTheory.bracket b b (letters G c) (letters G c)) (letters G c) := by
    rw [form, bilin_swap _ hg.square_central, one_smul, h1]
    simp only [form, bilin, neg_smul, Finset.sum_neg_distrib]
  have h3 : form b ω (GaugeTheory.bracket b b (letters G c) (letters G c)) (letters G c) =
      trilin (fun p q r => ω ⁅b p, b q⁆ (b r)) (letters G c) (letters G c) (letters G c) := by
    refine (bilin_left _ _ _ _ _).trans (congrArg (trilin · _ _ _) ?_)
    funext p q r
    exact sum_coord b (LinearMap.flip ω (b r)) ⁅b p, b q⁆
  rw [map_smul, hg.charge_bilin hc hF]
  simp only [hg.charge_letter hc hF, bilin_smul_right]
  linear_combination (norm := module) (-4 : ℂ)⁻¹ • h2 + (2 : ℂ)⁻¹ • h3

/-- `{F, B(c, [c, c])} = 0` for an invariant form `B` on `L`. -/
theorem charge_threeForm {B : LinearMap.BilinForm ℂ L} (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) :
    G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF)
      (form b B (letters G c) (GaugeTheory.bracket b b (letters G c) (letters G c))) = 0 := by
  let g := GaugeTheory.bracket b b (letters G c) (letters G c)
  have h0 (a : α) : GaugeTheory.bracket b b (letters G c) g a = 0 :=
    bracket_cubic b (fun p q => anticommute (hg.letter_odd p) (hg.letter_odd q)) a hg.square_central
  have h0' (a : α) : GaugeTheory.bracket b b g (letters G c) a = 0 := by
    have h1 := bracket_swap b hg.square_central a
    rwa [h0, neg_one_smul, eq_comm, neg_eq_zero] at h1
  have h1 : form b B g g = 0 := by
    rw [form_bracket hi]
    simp only [form, bilin, h0, mul_zero, smul_zero, Finset.sum_const_zero]
  have h2 (a : α) : G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF) (g a) = 0 := by
    refine (hg.charge_bilin hc hF _ _).trans ?_
    simp only [hg.charge_letter hc hF, bilin_smul_right]
    exact (congrArg₂ (fun x y => (2 : ℂ)⁻¹ • x - (2 : ℂ)⁻¹ • y) (h0' a) (h0 a)).trans (by simp)
  have h3 : bilin (fun p q => B (b p) (b q)) (letters G c) (fun q =>
      G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF) (g q)) = 0 := by
    simp only [bilin, h2, mul_zero, smul_zero, Finset.sum_const_zero]
  exact (hg.charge_bilin hc hF _ _).trans
    ((congrArg₂ (fun x y => (2 : ℂ)⁻¹ • x - y) h1 h3).trans (by simp))

/-- `{F, ∂_z c} = [c, ∂_z c]`. -/
theorem charge_derivative (z : Fin (h+r)) (a : α) :
    G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF)
      ((derivatives G.odd (h+r)).D z (letters G c a)) =
        GaugeTheory.bracket b b (letters G c) (CubicLevel.del z (letters G c)) a := by
  rw [← iterD_single, evolution_iterD, hg.charge_letter hc hF, map_smul, iterD_single,
    CubicLevel.derivative_square z hg.letter_odd, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- `{F, K(∂_z c, ∂_w c)} = 0` for an invariant form `K` on `L`. -/
theorem charge_bilinear (z w : Fin (h+r))
    {K : LinearMap.BilinForm ℂ L} (hK : ∀ x y u, K ⁅x, y⁆ u = K x ⁅y, u⁆) :
    G.evolution (fieldVariation G F) (fieldVariation_parity G hc hF)
      (form b K (CubicLevel.del z (letters G c)) (CubicLevel.del w (letters G c))) = 0 := by
  have h1 (p : α) := (hg.letter_odd p).derivative z
  have h2 : GaugeTheory.bracket b b (CubicLevel.del z (letters G c)) (letters G c) =
      GaugeTheory.bracket b b (letters G c) (CubicLevel.del z (letters G c)) := funext fun a => by
    rw [bracket_swap b fun p q => anticommute (h1 p) (hg.letter_odd q), neg_neg, one_smul]
  refine (derivation_bilin _ (twist G.odd 1) (evolution_mul G _ _) _ (ε := -1) (fun p => by
    simpa using twist_homogeneous 1 (h1 p)) _).trans ?_
  simp only [hg.charge_derivative hc hF]
  rw [neg_one_smul, ← h2]
  exact add_neg_eq_zero.mpr (form_bracket hK _ _ _)

end Variation

end Ghosts

section Criteria

omit [Fintype ι] [Fintype α] in
/-- A linear condition on the vectors of `L` holds if it holds for the vectors of a basis. -/
theorem basis_induction (b : Module.Basis α ℂ L) {P : L → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (z : ℂ) x, P x → P (z • x))
    (basis : ∀ a, P (b a)) (x : L) : P x := by
  refine Submodule.span_induction (p := fun x _ => P x) ?_ zero (fun x y _ _ => add x y)
    (fun z x _ => smul z x) (b.mem_span x)
  rintro _ ⟨a, rfl⟩
  exact basis a

omit [Fintype ι] [Fintype α] in
/-- The cocycle condition holds if it holds for the vectors of a basis. -/
theorem cocycle_basis (b : Module.Basis α ℂ L) {ω : LinearMap.BilinForm ℂ L} (h : ∀ p q r,
    ω ⁅b p, b q⁆ (b r) + ω ⁅b q, b r⁆ (b p) + ω ⁅b r, b p⁆ (b q) = 0) (x y z : L) :
    ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0 := by
  induction x using basis_induction b with
  | zero => simp
  | add x x' hx hx' =>
    simp only [add_lie, lie_add, map_add, LinearMap.add_apply]
    linear_combination hx + hx'
  | smul u x hx =>
    simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination u * hx
  | basis p =>
    induction y using basis_induction b with
    | zero => simp
    | add x x' hx hx' =>
      simp only [add_lie, lie_add, map_add, LinearMap.add_apply]
      linear_combination hx + hx'
    | smul u x hx =>
      simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      linear_combination u * hx
    | basis q =>
      induction z using basis_induction b with
      | zero => simp
      | add x x' hx hx' =>
        simp only [add_lie, lie_add, map_add, LinearMap.add_apply]
        linear_combination hx + hx'
      | smul u x hx =>
        simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
        linear_combination u * hx
      | basis r => exact h p q r

variable {G : PairingData ι (h+r) (t+s)} {F : Alg G.odd (h+r)} {b : Module.Basis α ℂ L}
  {c : α → ι} (hg : Ghosts G F b c) (hc : 0 < r+s) (hB : G.Consistent F)

include hg hc hB

/-- **Linear forms of the ghosts.** Let `F` define a theory in the bulk, and let `s ≥ 2`, or let the
condition `Charged` on the letters hold, so that only graphs with a single edge join the bulk to the
defect in the vector field. On a defect of odd dimension `λ(c)` defines a theory if and only if the
linear form `λ` vanishes on `[L, L]`. -/
theorem Ghosts.linear_iff (hp : Odd (h+t)) (l : L →ₗ[ℂ] ℂ) (hm : 2 ≤ s ∨ ∃ β, Charged G F
      (restrictOp G (t := t) (∑ a, l (b a) • letters G c a)) β) :
    Oriented.Consistent G F (restrictOp G (∑ a, l (b a) • letters G c a)) ↔
      ∀ x y : L, l ⁅x, y⁆ = 0 := by
  have hO : Homogeneous G.odd (h+t) (∑ a, l (b a) • letters G c a) :=
    Homogeneous.sum _ fun a _ => ((hg.letter_odd a).congr
      (by rw [hp.neg_one_pow, pow_one])).smul _
  rw [consistent_iff hc hB.compatible hB.homogeneous (restrictOp_homogeneous _ hO) hm,
    and_iff_right hB, bulkCharge_restrict, hg.charge_linear hc hB.homogeneous]
  constructor
  · intro h0
    have h1 := class_bulk h0
    rw [map_smul, smul_eq_zero_iff_right (by norm_num)] at h1
    have h2 (p q : α) : l ⁅b p, b q⁆ = 0 := by
      have h3 := (class_bilin_zero_iff G hg.odd hg.injective _).mp h1 p q
      rw [← lie_skew (b q), map_neg] at h3
      linear_combination (1 / 2 : ℂ) * h3
    have h4 : (LieAlgebra.ad ℂ L : L →ₗ[ℂ] Module.End ℂ L).compr₂ l = 0 :=
      b.ext fun p => b.ext fun q => h2 p q
    exact fun x y => LinearMap.congr_fun₂ h4 x y
  · intro h0
    simp only [bilin, h0, zero_smul, Finset.sum_const_zero, smul_zero, map_zero]

/-- **Two-forms of the ghosts.** Let `F` define a theory in the bulk, and let `s ≥ 2`, or let the
condition `Charged` on the letters hold, so that only graphs with a single edge join the bulk to the
defect in the vector field. On a defect of even dimension, for example at a point, `½ ω(c, c)`
defines a theory if and only if the antisymmetric form `ω` is a cocycle of `L`. -/
theorem Ghosts.twoForm_iff (hp : Even (h+t)) {ω : LinearMap.BilinForm ℂ L}
    (hω : ∀ x y, ω x y = -ω y x) (hm : 2 ≤ s ∨ ∃ β, Charged G F
      (restrictOp G (t := t) ((2 : ℂ)⁻¹ • form b ω (letters G c) (letters G c))) β) :
    Oriented.Consistent G F
        (restrictOp G ((2 : ℂ)⁻¹ • form b ω (letters G c) (letters G c))) ↔
      ∀ x y z, ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0 := by
  have hO : Homogeneous G.odd (h+t) ((2 : ℂ)⁻¹ • form b ω (letters G c) (letters G c)) :=
    ((bilin_homogeneous _ hg.letter_odd hg.letter_odd).smul _).congr
      (by rw [hp.neg_one_pow, neg_one_sq])
  rw [consistent_iff hc hB.compatible hB.homogeneous (restrictOp_homogeneous _ hO) hm,
    and_iff_right hB, bulkCharge_restrict, hg.charge_twoForm hc hB.homogeneous hω]
  constructor
  · intro h0
    refine cocycle_basis b fun p q u => ?_
    have h1 := class_bulk h0
    rw [map_smul, smul_eq_zero_iff_right (by norm_num)] at h1
    have h2 := cubic_class G hg.injective hg.odd h1 p q u
    have h3 (x y z : L) : ω ⁅x, y⁆ z = -ω ⁅y, x⁆ z := by
      rw [← lie_skew, map_neg, LinearMap.neg_apply]
    rw [h3 (b q) (b p), h3 (b p) (b u), h3 (b u) (b q)] at h2
    linear_combination (1 / 2 : ℂ) * h2
  · intro h0
    have h1 := sum_jacobi (letters G c)
      (fun p q => (anticommute (hg.letter_odd p) (hg.letter_odd q)).trans (neg_one_smul ℂ _))
      (fun p q u => algebraMap ℂ (Alg G.odd (h+r)) (ω ⁅b p, b q⁆ (b u))) fun p q u => by
        rw [← map_add, ← map_add, h0, map_zero]
    have h2 : trilin (fun p q r => ω ⁅b p, b q⁆ (b r)) (letters G c) (letters G c) (letters G c) =
        0 := by
      rw [← h1]
      simp only [trilin, Algebra.smul_def, Algebra.commutes (R := ℂ)]
    rw [h2, smul_zero, map_zero, map_zero]

/-- **Invariant forms and ghosts.** Let `F` define a theory in the bulk, and let `s ≥ 2`, or let the
condition `Charged` on the letters hold, so that only graphs with a single edge join the bulk to the
defect in the vector field. On a defect of odd dimension `B(c, [c, c])` defines a theory for every
invariant form `B` on `L`. -/
theorem Ghosts.threeForm (hp : Odd (h+t)) {B : LinearMap.BilinForm ℂ L}
    (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hm : 2 ≤ s ∨ ∃ β, Charged G F (restrictOp G (t := t)
      (form b B (letters G c) (GaugeTheory.bracket b b (letters G c) (letters G c)))) β) :
    Oriented.Consistent G F (restrictOp G
      (form b B (letters G c) (GaugeTheory.bracket b b (letters G c) (letters G c)))) := by
  have hO : Homogeneous G.odd (h+t)
      (form b B (letters G c) (GaugeTheory.bracket b b (letters G c) (letters G c))) :=
    (bilin_homogeneous _ hg.letter_odd hg.square_even).congr
      (by rw [hp.neg_one_pow, Odd.neg_one_pow (by decide)])
  rw [consistent_iff hc hB.compatible hB.homogeneous (restrictOp_homogeneous _ hO) hm,
    and_iff_right hB, bulkCharge_restrict, hg.charge_threeForm hc hB.homogeneous hi, map_zero,
    map_zero]

/-- **Bilinears of the derivatives of the ghosts.** Let `F` define a theory in the bulk, and let `s
≥ 2`, or let the condition `Charged` on the letters hold, so that only graphs with a single edge
join the bulk to the defect in the vector field. On a defect of even dimension `K(∂_z c, ∂_w c)`
defines a theory for every invariant form `K` on `L` and all holomorphic directions `z` and `w`. -/
theorem Ghosts.bilinear (hp : Even (h+t)) (z w : Fin (h+r))
    {K : LinearMap.BilinForm ℂ L} (hK : ∀ x y u, K ⁅x, y⁆ u = K x ⁅y, u⁆)
    (hm : 2 ≤ s ∨ ∃ β, Charged G F (restrictOp G (t := t)
      (form b K (CubicLevel.del z (letters G c)) (CubicLevel.del w (letters G c)))) β) :
    Oriented.Consistent G F (restrictOp G
      (form b K (CubicLevel.del z (letters G c)) (CubicLevel.del w (letters G c)))) := by
  have hO : Homogeneous G.odd (h+t)
      (form b K (CubicLevel.del z (letters G c)) (CubicLevel.del w (letters G c))) :=
    (bilin_homogeneous _ (fun p => (hg.letter_odd p).derivative z) fun q =>
      (hg.letter_odd q).derivative w).congr (by rw [hp.neg_one_pow, neg_one_sq])
  rw [consistent_iff hc hB.compatible hB.homogeneous (restrictOp_homogeneous _ hO) hm,
    and_iff_right hB, bulkCharge_restrict, hg.charge_bilinear hc hB.homogeneous z w hK, map_zero,
    map_zero]

end Criteria

end Ghosts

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

/-- The product of two linear expressions in anticommuting elements as a two-form. -/
theorem linear_mul {A α : Type*} [Ring A] [Algebra ℂ A] [Fintype α] {c : α → A}
    (hc : ∀ p q, c p * c q = (-1 : ℂ) • (c q * c p)) (l m : α → ℂ) :
    (∑ p, l p • c p) * ∑ q, m q • c q =
      (2 : ℂ)⁻¹ • ∑ p, ∑ q, (l p * m q - l q * m p) • (c p * c q) := by
  have h1 : (∑ p, l p • c p) * ∑ q, m q • c q = bilin (fun p q => l p * m q) c c := by
    simp only [bilin, Finset.sum_mul_sum, smul_mul_smul_comm]
  have h2 := bilin_swap (fun p q => l p * m q) hc
  have h3 : ∑ p, ∑ q, (l p * m q - l q * m p) • (c p * c q) =
      bilin (fun p q => l p * m q) c c - bilin (fun q p => l p * m q) c c := by
    simp only [bilin, sub_smul, Finset.sum_sub_distrib]
  rw [h1, h3]
  linear_combination (norm := module) (2 : ℂ)⁻¹ • h2

section Traces

/-- A derivation acts on matrices, entry by entry, as a derivation. -/
theorem derivation_matrix {A n : Type*} [CommRing A] [Algebra ℂ A] [Fintype n]
    (D : Derivation ℂ A A) (M N : Matrix n n A) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    Matrix.add_apply, Finset.sum_add_distrib]
  rw [add_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- If a derivation acts on a matrix as a commutator, it annihilates the traces of its powers. -/
theorem derivation_trace {A n : Type*} [CommRing A] [Algebra ℂ A] [Fintype n] [DecidableEq n]
    (D : Derivation ℂ A A) {M N : Matrix n n A} (h : M.map D = N * M - M * N) (k : ℕ) :
    D (M ^ k).trace = 0 := by
  have h1 : (M ^ k).map D = N * M ^ k - M ^ k * N := by
    induction k with
    | zero =>
      ext i j
      rw [pow_zero, mul_one, one_mul, sub_self, Matrix.map_apply, Matrix.one_apply]
      split_ifs
      · exact D.map_one_eq_zero
      · exact map_zero D
    | succ k ih =>
      rw [pow_succ, derivation_matrix, ih, h]
      noncomm_ring
  have h2 : D (M ^ k).trace = ((M ^ k).map D).trace := map_sum D _ _
  rw [h2, h1, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

attribute [local instance 100] LieRing.ofAssociativeRing

section Representation

variable {α : Type} [Fintype α] {n L : Type*} [Fintype n] [DecidableEq n] [LieRing L]
  [LieAlgebra ℂ L] (b : Module.Basis α ℂ L) (ρ : L →ₗ⁅ℂ⁆ Matrix n n ℂ)

/-- The matrix `ρ(X) = ∑ X^a ρ(b_a)` of a field `X` in the adjoint representation of `L`, for a
representation `ρ` of `L` by matrices. -/
def fieldMatrix : Matrix n n (MvPolynomial α ℂ) :=
  ∑ a, (X a : MvPolynomial α ℂ) • (ρ (b a)).map C

/-- The traces of the powers of `ρ(X)` are invariant polynomials on `L`. -/
theorem trace_invariant (k : ℕ) (a : α) : ∑ i, (∑ j, C (b.repr ⁅b a, b j⁆ i) * X j) *
    pderiv i (fieldMatrix b ρ ^ k).trace = 0 := by
  let D : Derivation ℂ (MvPolynomial α ℂ) (MvPolynomial α ℂ) :=
    mkDerivation ℂ fun i => ∑ j, C (b.repr ⁅b a, b j⁆ i) * X j
  have hD (i : α) : D (X i) = ∑ j, C (b.repr ⁅b a, b j⁆ i) * X j := mkDerivation_X _ _ _
  have h1 (j : α) (u v : n) : ∑ i, b.repr ⁅b a, b j⁆ i * ρ (b i) u v = ρ ⁅b a, b j⁆ u v := by
    conv_rhs => rw [← b.sum_repr ⁅b a, b j⁆]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h2 : (fieldMatrix b ρ).map D =
      ∑ j, (X j : MvPolynomial α ℂ) • (ρ ⁅b a, b j⁆).map C := by
    refine Matrix.ext fun u v => ?_
    simp only [fieldMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, Derivation.leibniz, hD, derivation_C, mul_zero, zero_add, ← h1, Finset.mul_sum,
      map_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h3 : (fieldMatrix b ρ).map D =
      (ρ (b a)).map C * fieldMatrix b ρ - fieldMatrix b ρ * (ρ (b a)).map C := by
    rw [h2, fieldMatrix, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LieHom.map_lie, Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
      ← Matrix.map_mul, ← Matrix.map_mul]
    exact congrArg _ (Matrix.ext fun u v => map_sub C _ _)
  have h4 := derivation_trace D h3 k
  rw [Poisson.derivation_eq] at h4
  simpa only [hD] using h4

/-- **Traces of powers.** Let the matter field `X` be in the adjoint representation of `L`, and let
`ρ` be a representation of `L` by matrices. On a defect of even dimension without fields of its own,
for example at a point, the density `tr ρ(X)^k` defines a theory for every `k`. -/
theorem gauge_trace {h t r s : ℕ} (hc : 0 < r+s)
    {W : Alg (cotangentOdd (h+r) (t+s) (parity α α)) (h+r)}
    (hW : W ∈ baseJets (h+r) (t+s) (parity α α))
    (hB : (cotangent (h+r) (t+s) (parity α α)).Consistent (density b b W)) (hp : Even (h+t))
    (k : ℕ) : Oriented.Consistent (cotangent (h+r) (t+s) (parity α α)) (density b b W)
      (restrictOp _ (GaugeTheory.polynomial (fieldMatrix b ρ ^ k).trace)) :=
  (gauge_function b b hc hW hB hp _).mpr (trace_invariant b ρ k)

end Representation

section GeneralLinear

variable {n : Type} [Fintype n] [DecidableEq n] {r s : ℕ} (hs : 1 ≤ s)

/-- For the identity of `gl_n` this is the matrix of the variables. -/
theorem fieldMatrix_general : fieldMatrix (Matrix.stdBasis ℂ n n) LieHom.id =
    Matrix.mvPolynomialX n n ℂ := by
  refine Matrix.ext fun i j => ?_
  simp [fieldMatrix, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.stdBasis_eq_single,
    Matrix.single_apply, ite_and, apply_ite]

include hs

/-- **The operators `tr X^k` of `gl_n`.** The bulk is BF theory of `gl_n` with a matter field `X` in
the adjoint representation and has a topological direction. Then `tr X^k` at a point defines a
theory for every `k`. -/
theorem gl_trace (k : ℕ) : Oriented.Consistent (h := 0) (t := 0)
    (cotangent (0+r) (0+s) (parity (n × n) (n × n)))
    (density (Matrix.stdBasis ℂ n n) (Matrix.stdBasis ℂ n n) 0)
    (restrictOp _ (GaugeTheory.polynomial (Matrix.mvPolynomialX n n ℂ ^ k).trace)) := by
  rw [← fieldMatrix_general]
  exact gauge_trace _ LieHom.id (by omega) (zero_mem _) (gauge_matter _ _ (by omega)) Even.zero k

/-- A matrix element `X^{ij}` with `i ≠ j` at a point does not define a theory in the same bulk. -/
theorem gl_entry {i j : n} (hij : i ≠ j) : ¬Oriented.Consistent (h := 0) (t := 0)
    (cotangent (0+r) (0+s) (parity (n × n) (n × n)))
    (density (Matrix.stdBasis ℂ n n) (Matrix.stdBasis ℂ n n) 0)
    (restrictOp _ (GaugeTheory.polynomial (X (i, j)))) := by
  intro h0
  have h1 := (gauge_function _ _ (by omega) (zero_mem _) (gauge_matter _ _ (by omega))
    Even.zero _).mp h0 (i, i)
  have h2 := congrArg (eval fun u : n × n => if u = (i, j) then 1 else 0) h1
  have h3 (M : Matrix n n ℂ) : (Matrix.stdBasis ℂ n n).repr M (i, j) = M i j := rfl
  simp only [pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_sum, map_mul, eval_C, eval_X, map_zero,
    h3, Matrix.stdBasis_eq_single, Ring.lie_def, Matrix.sub_apply] at h2
  simp [hij.symm] at h2

/-- The density `tr(c) c^{ij}` with `i ≠ j` at a point does not define a theory in the same bulk.
It is `½ ω(c, c)` for `ω(x, y) = tr(x) y_ij - tr(y) x_ij`, which is not a cocycle. -/
theorem gl_twoForm {i j : n} (hij : i ≠ j) : ¬Oriented.Consistent (h := 0) (t := 0)
    (cotangent (0+r) (0+s) (parity (n × n) (n × n)))
    (density (Matrix.stdBasis ℂ n n) (Matrix.stdBasis ℂ n n) 0)
    (restrictOp _ ((∑ k, ghost (k, k)) * ghost (i, j))) := by
  let l := Matrix.traceLinearMap n ℂ ℂ
  let m := Matrix.entryLinearMap ℂ ℂ i j
  let ω : LinearMap.BilinForm ℂ (Matrix n n ℂ) := LinearMap.mk₂ ℂ (fun x y => l x * m y - l y * m x)
    (fun _ _ _ => by simp only [map_add]; ring)
    (fun _ _ _ => by simp only [map_smul, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [map_add]; ring)
    (fun _ _ _ => by simp only [map_smul, smul_eq_mul]; ring)
  have hω (x y : Matrix n n ℂ) : ω x y = x.trace * y i j - y.trace * x i j := rfl
  have h1 := linear_mul (fun p q : n × n => anticommute (ghost_odd (H := 0+r) (T := 0+s)
    (β := n × n) p) (ghost_odd q)) (l ∘ Matrix.stdBasis ℂ n n) (m ∘ Matrix.stdBasis ℂ n n)
  have h2 : ∑ p, l (Matrix.stdBasis ℂ n n p) • ghost (H := 0+r) (T := 0+s) (β := n × n) p =
      ∑ k, ghost (k, k) := by
    simp [l, Fintype.sum_prod_type, Matrix.stdBasis_eq_single, Matrix.trace, Matrix.single_apply,
      ite_and, ite_smul]
  have h3 : ∑ q, m (Matrix.stdBasis ℂ n n q) • ghost (H := 0+r) (T := 0+s) (β := n × n) q =
      ghost (i, j) := by
    simp [m, Fintype.sum_prod_type, Matrix.stdBasis_eq_single, Matrix.single_apply, ite_and,
      ite_smul]
  intro h0
  rw [← h2, ← h3] at h0
  have h4 := (gauge_twoForm (ω := ω) _ _ (by omega) (zero_mem _) (gauge_matter _ _ (by omega))
    Even.zero fun x y => by rw [hω, hω]; ring).mp ((congrArg (fun O => Oriented.Consistent (h := 0)
      (t := 0) (cotangent (0+r) (0+s) (parity (n × n) (n × n))) _ (restrictOp _ O)) h1).mp h0)
        (Matrix.single i i 1) (Matrix.single i j 1) 1
  have := Nonempty.intro i
  simp [hω, Ring.lie_def, hij, hij.symm] at h4

end GeneralLinear

end Traces

section Poisson

variable {β : Type} [Fintype β] {π : β → β → MvPolynomial β ℂ} {w : MvPolynomial β ℂ}

/-- An odd derivation with the values `𝒬 X^i = ∑ η_j π^{ij}(X)` has the values
`𝒬 f(X) = ∑ η_i {f, X^i}(X)` on polynomials, where `{f, g} = ∑ π^{ij} ∂_i f ∂_j g`. -/
theorem poisson_derivation {H T : ℕ} {Q : Alg (cotangentOdd H T fun _ : β => false) H →ₗ[ℂ]
      Alg (cotangentOdd H T fun _ : β => false) H}
    (hQ : ∀ x y, Q (x * y) = Q x * y + twist _ 1 x * Q y) (h0 : ∀ z, Q (algebraMap ℂ _ z) = 0)
    (hX : ∀ i, Q (jet _ (.inl i) 0) = ∑ j, Poisson.momentum H T j * evenPolynomial H T (π i j))
    (f : MvPolynomial β ℂ) : Q (evenPolynomial H T f) =
      ∑ i, Poisson.momentum H T i * evenPolynomial H T (∑ l, π l i * pderiv l f) := by
  have h1 (i : β) : twist (cotangentOdd H T fun _ : β => false) 1 (jet _ (.inl i) (0 : Fin H → ℕ)) =
      jet _ (.inl i) 0 := by
    rw [twist_homogeneous 1 (homogeneous_jet _ _ _)]
    exact one_smul ℂ _
  have h2 (i j : β) : jet (cotangentOdd H T fun _ : β => false) (.inl i) 0 * Q (jet _ (.inl j) 0) =
      Q (jet _ (.inl j) 0) * jet _ (.inl i) 0 := by
    have h3 := Poisson.even_central (H := H) (T := T) (X i) (Q (jet _ (.inl j) 0))
    rwa [evenPolynomial, centralEval_X] at h3
  have h3 := derivation_centralEval (fun i : β => jet (cotangentOdd H T fun _ : β => false)
    (.inl i) (0 : Fin H → ℕ)) even_commute Q (twist _ 1) hQ h0 h1 h2 f
  refine h3.trans ?_
  simp only [hX, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- A sum `∑ η_i P_i(X)` is a total derivative, up to a constant, only if all `P_i` are zero. -/
theorem poisson_class {H T : ℕ} (hd : 0 < H + T) (he : Even (H + T)) {P : β → MvPolynomial β ℂ}
    (h0 : (cotangent H T fun _ : β => false).localClass
      (∑ i, Poisson.momentum H T i * evenPolynomial H T (P i)) = 0) (i : β) : P i = 0 := by
  have h1 := Poisson.partial_body h0 i
  simpa only [Poisson.partial_sum _ hd he, Poisson.partial_even_momentum, mul_zero,
    Finset.sum_const_zero, sub_zero, Poisson.body_even] using h1

variable {h t r s : ℕ}

/-- `{F, f(X)} = ∑ η_i {f, X^i}(X)` for the density `F` of the Poisson sigma model. -/
theorem poisson_charge (hc : 0 < r+s) (he : Even (h+r+(t+s))) (hπ : ∀ i j, π i j = -π j i)
    (hF : Homogeneous (cotangent (h+r) (t+s) fun _ : β => false).odd (h+r+(t+s))
      (Poisson.density (h+r) (t+s) π w)) (f : MvPolynomial β ℂ) :
    (cotangent (h+r) (t+s) fun _ : β => false).evolution
      (fieldVariation (cotangent (h+r) (t+s) fun _ : β => false) (Poisson.density (h+r) (t+s) π w))
      (fieldVariation_parity _ hc hF) (evenPolynomial (h+r) (t+s) f) =
    ∑ i, Poisson.momentum (h+r) (t+s) i * evenPolynomial (h+r) (t+s) (∑ l, π l i * pderiv l f) := by
  refine poisson_derivation (evolution_mul (cotangent (h+r) (t+s) fun _ : β => false) _ _)
    (evolution_scalar (cotangent (h+r) (t+s) fun _ : β => false) _ _) (fun i => ?_) f
  rw [evolution_jet, iterD_zero, fieldVariation, Fintype.sum_sum_type]
  simp only [zero_smul, Finset.sum_const_zero, zero_add, ite_smul, one_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact Poisson.euler_momentum (dim_pos hc) he hπ i

variable (hs : 2 ≤ s) (hp : Even (h+t)) (he : Even (h+r+(t+s)))

include hs hp he

/-- **Functions in Poisson sigma models.** Let `H+T` be even and `π` an antisymmetric matrix of
polynomials. Let the defect have even dimension, for example zero, no fields of its own, and at
least two topological directions normal to it. The density `½ ∑ π^{ij}(X) η_i η_j + w(X)` in the
bulk and the density `f(X)` on the defect define a theory if and only if `π` satisfies the Jacobi
identity and `w` and `f` are Casimir functions. -/
theorem poisson_function (hπ : ∀ i j, π i j = -π j i) (f : MvPolynomial β ℂ) :
    Oriented.Consistent (cotangent (h+r) (t+s) fun _ : β => false)
        (Poisson.density (h+r) (t+s) π w) (restrictOp _ (evenPolynomial (h+r) (t+s) f)) ↔
      ((∀ i j k, ∑ l, (π l i * pderiv l (π j k) + π l j * pderiv l (π k i) +
        π l k * pderiv l (π i j)) = 0) ∧ ∀ i, ∑ l, π l i * pderiv l w = 0) ∧
      ∀ i, ∑ l, π l i * pderiv l f = 0 := by
  have hc : 0 < r+s := by omega
  rw [← poissonSigma_iff (by omega) he hπ]
  have key (hB : (cotangent (h+r) (t+s) fun _ : β => false).Consistent
      (Poisson.density (h+r) (t+s) π w)) : Oriented.Consistent
        (cotangent (h+r) (t+s) fun _ : β => false) (Poisson.density (h+r) (t+s) π w)
          (restrictOp _ (evenPolynomial (h+r) (t+s) f)) ↔ ∀ i, ∑ l, π l i * pderiv l f = 0 := by
    have hO : Homogeneous (cotangent (h+r) (t+s) fun _ : β => false).odd (h+t)
        (evenPolynomial (h+r) (t+s) f) :=
      (Poisson.even_homogeneous f).congr (by rw [pow_zero, hp.neg_one_pow])
    rw [consistent_iff hc hB.compatible hB.homogeneous (restrictOp_homogeneous _ hO) (.inl hs),
      and_iff_right hB, bulkCharge_restrict, poisson_charge hc he hπ hB.homogeneous]
    refine ⟨fun h0 => poisson_class (dim_pos hc) he (class_bulk h0), fun h0 => ?_⟩
    simp only [h0, map_zero, mul_zero, Finset.sum_const_zero]
  exact ⟨fun h0 => ⟨h0.bulk, (key h0.bulk).mp h0⟩, fun h0 => (key h0.1).mpr h0.2⟩

omit hs hp he in
/-- The Poisson sigma model on `ℝ^2` with a function `f(X)` at a point. -/
theorem poisson_plane (hπ : ∀ i j, π i j = -π j i) (f : MvPolynomial β ℂ) :
    Oriented.Consistent (h := 0) (t := 0) (r := 0) (s := 2) (cotangent 0 2 fun _ : β => false)
        (Poisson.density 0 2 π w) (restrictOp (h := 0) (t := 0) (r := 0) (s := 2)
          (cotangent 0 2 fun _ : β => false) (evenPolynomial 0 2 f)) ↔
      ((∀ i j k, ∑ l, (π l i * pderiv l (π j k) + π l j * pderiv l (π k i) +
        π l k * pderiv l (π i j)) = 0) ∧ ∀ i, ∑ l, π l i * pderiv l w = 0) ∧
      ∀ i, ∑ l, π l i * pderiv l f = 0 :=
  poisson_function le_rfl Even.zero (by decide) hπ f

/-- **Functions on a symplectic vector space.** Let the dimensions be as in `poisson_function`. For
a constant bracket `{X_i, X_j} = m_ij` with an antisymmetric invertible matrix `m` the density
`f(X)` defines a theory if and only if `f` is constant. -/
theorem poisson_symplectic [DecidableEq β] {m : β → β → ℂ} (hm : ∀ i j, m i j = -m j i)
    (hd : (Matrix.of m).det ≠ 0) (f : MvPolynomial β ℂ) :
    Oriented.Consistent (cotangent (h+r) (t+s) fun _ : β => false)
        (Poisson.density (h+r) (t+s) (fun i j => C (m i j)) 0)
        (restrictOp _ (evenPolynomial (h+r) (t+s) f)) ↔ ∃ z, f = C z := by
  rw [poisson_function hs hp he fun i j => by rw [hm, map_neg]]
  refine ⟨fun h0 => ?_, ?_⟩
  · have h1 : Matrix.vecMul (fun l => pderiv l f) ((Matrix.of m).map C) = 0 := funext fun i =>
      (Finset.sum_congr rfl fun l _ => mul_comm _ _).trans (h0.2 i)
    have h2 := Matrix.eq_zero_of_vecMul_eq_zero (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero_iff _ (C_injective β ℂ)).mpr hd) h1
    refine ⟨f.coeff 0, MvPolynomial.ext _ _ fun u => ?_⟩
    rw [coeff_C]
    split_ifs with hu
    · rw [hu]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (Ne.symm hu)
      have h3 := congrArg (·.coeff (u - Finsupp.single i 1)) (congrFun h2 i)
      have h4 : u - Finsupp.single i 1 + Finsupp.single i 1 = u :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
      have h5 : ((u - Finsupp.single i 1 : β →₀ ℕ) i : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
      simp only [coeff_pderiv, h4, Pi.zero_apply] at h3
      exact (mul_eq_zero.mp h3).resolve_right h5
  · rintro ⟨z, rfl⟩
    exact ⟨⟨fun i j k => by simp, fun i => by simp⟩, fun i => by simp⟩

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Module.Basis β ℂ L)

/-- **Functions of the field `B` in BF theory.** Let the dimensions be as in `poisson_function`. For
the bracket `{X_i, X_j} = ⁅b_i, b_j⁆` on the dual space of a Lie algebra `L` and an invariant
potential `w` in the bulk the density `f(X)` on the defect defines a theory if and only if `f` is
invariant. -/
theorem poisson_invariant (hw : ∀ x, Poisson.coadjoint b x w = 0) (f : MvPolynomial β ℂ) :
    Oriented.Consistent (cotangent (h+r) (t+s) fun _ : β => false)
        (Poisson.density (h+r) (t+s) (fun i j => ∑ k, C (b.repr ⁅b i, b j⁆ k) * X k) w)
        (restrictOp _ (evenPolynomial (h+r) (t+s) f)) ↔ ∀ x, Poisson.coadjoint b x f = 0 := by
  have h1 (i j : β) : ∑ k, C (b.repr ⁅b i, b j⁆ k) * X k =
      -∑ k, C (b.repr ⁅b j, b i⁆ k) * (X k : MvPolynomial β ℂ) := by
    rw [← Poisson.linear_apply, ← Poisson.linear_apply, ← lie_skew, map_neg]
  have h2 (x : L) : Poisson.coadjoint b x f = ∑ l, Poisson.linear b ⁅x, b l⁆ * pderiv l f := by
    rw [Poisson.derivation_eq]
    exact Finset.sum_congr rfl fun l _ => by rw [Poisson.coadjoint, mkDerivation_X]
  have h3 (i : β) : ∑ l, (∑ k, C (b.repr ⁅b l, b i⁆ k) * X k) * pderiv l f =
      -Poisson.coadjoint b (b i) f := by
    rw [h2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [h1, Poisson.linear_apply, neg_mul]
  have hB := (poissonSigma_iff (H := h+r) (T := t+s) (by omega) he h1).mp
    (poissonSigma_lie b (by omega) he hw)
  rw [poisson_function hs hp he h1, and_iff_right hB]
  simp only [h3, neg_eq_zero]
  refine ⟨fun h0 x => ?_, fun h0 i => h0 _⟩
  induction x using basis_induction b with
  | zero => simp [h2]
  | add x y hx hy =>
    rw [h2] at hx hy ⊢
    simp only [add_lie, map_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul z x hx =>
    rw [h2] at hx ⊢
    simp only [smul_lie, map_smul, smul_mul_assoc, ← Finset.smul_sum, hx, smul_zero]
  | basis i => exact h0 i

/-- **The quadratic Casimir function** of a nondegenerate invariant form, times any number, defines
a theory as a density on the defect in BF theory with a cosmological term. The dimensions are as
in `poisson_function`. -/
theorem poisson_quadratic {B : LinearMap.BilinForm ℂ L} (hB : B.Nondegenerate)
    (hi : B.lieInvariant L) (k k' : ℂ) :
    Oriented.Consistent (cotangent (h+r) (t+s) fun _ : β => false)
      (Poisson.density (h+r) (t+s) (fun i j => ∑ k, C (b.repr ⁅b i, b j⁆ k) * X k)
        (k • Poisson.casimir b hB))
      (restrictOp _ (evenPolynomial (h+r) (t+s) (k' • Poisson.casimir b hB))) := by
  have h1 (k : ℂ) (x : L) : Poisson.coadjoint b x (k • Poisson.casimir b hB) = 0 := by
    rw [Derivation.map_smul, Poisson.coadjoint_casimir b hB hi, smul_zero]
  exact (poisson_invariant hs hp he b (h1 k) _).mpr (h1 k')

end Lie

end Poisson

section ChernSimons

variable {α : Type} [Fintype α] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {B : LinearMap.BilinForm ℂ L} {h t r s : ℕ}

/-- The odd derivation of the operators in odd fields `c^a` which commutes with the holomorphic
derivatives and has the values `𝒬 c^a = ½ [c, c]^a`. -/
def ghostCharge (H : ℕ) (b : Module.Basis α ℂ L) :
    Alg (fun _ : α => true) H →ₗ[ℂ] Alg (fun _ : α => true) H :=
  derivation _ 1 (fun a p => iterD _ p ((2 : ℂ)⁻¹ •
    GaugeTheory.bracket b b (ChernSimons.ghost H) (ChernSimons.ghost H) a)) fun _ p =>
      ((bilin_homogeneous (k := 1) (l := 1) _ (fun q => homogeneous_jet _ q 0) fun q =>
        homogeneous_jet _ q 0).smul _).iterD p

variable (ho : Odd (h+r+(t+s))) (hB : B.Nondegenerate) (hsymm : B.IsSymm)
  (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (b : Module.Basis α ℂ L)

include hsymm hi

/-- The fields `c^a` of a theory of Chern–Simons type are ghosts. -/
theorem chernSimons_ghosts :
    Ghosts (ChernSimons.free ho hB b) (ChernSimons.density (h+r) B b) b id where
  injective := Function.injective_id
  odd _ := rfl
  variation a := by
    have h1 (u : L) : ∑ j, (ChernSimons.free ho hB b).pair j a * B u (b j) = b.repr u a := by
      have h2 : ∑ j, (ChernSimons.free ho hB b).pair j a • LinearMap.flip B (b j) = b.coord a :=
        b.ext fun p => by
          have h3 := ChernSimons.free_inverse ho hB b a p
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul,
            Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
          rw [← h3]
          exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (hsymm.eq _ _)
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul,
        Module.Basis.coord_apply] using LinearMap.congr_fun h2 u
    change ∑ j, (ChernSimons.free ho hB b).pair j a •
      Operator.euler (fun _ => true) j (ChernSimons.density (h+r) B b) = _
    simp only [ChernSimons.euler_density hsymm hi, smul_comm _ (2 : ℂ)⁻¹, ← Finset.smul_sum]
    refine congrArg _ ?_
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_smul, h1]
    rfl

/-- The charge of a theory of Chern–Simons type does not depend on the form `B`. -/
theorem evolution_ghosts (hc : 0 < r+s)
    (hF : Homogeneous (ChernSimons.free ho hB b).odd (h+r+(t+s)) (ChernSimons.density (h+r) B b)) :
    (ChernSimons.free ho hB b).evolution
      (fieldVariation (ChernSimons.free ho hB b) (ChernSimons.density (h+r) B b))
      (fieldVariation_parity _ hc hF) = ghostCharge (h+r) b := by
  have h1 (V V' : α → (Fin (h+r) → ℕ) → Alg (fun _ : α => true) (h+r)) (hV hV') (h0 : V = V') :
      derivation (fun _ : α => true) 1 V hV = derivation _ 1 V' hV' := by
    subst h0
    rfl
  exact h1 _ _ _ _ (funext fun a => congrArg (fun x p => iterD (fun _ : α => true) p x)
    ((chernSimons_ghosts ho hB hsymm hi b).variation a))

variable (hs : 2 ≤ s)

include hs

/-- **Densities on a defect in a theory of Chern–Simons type.** Let there be at least two
topological directions normal to the defect. A density `O` in the jets of the fields `c^a` on the
defect `ℂ^h × ℝ^t`, without fields of its own, defines a theory if and only if `𝒬 O` is a total
derivative along the defect, up to a constant. Here `𝒬 c = ½ [c, c]`. -/
theorem chernSimons_operator {O : Alg (fun _ : α => true) (h+r)}
    (hO : Homogeneous (fun _ : α => true) (h+t) O) :
    Oriented.Consistent (ChernSimons.free ho hB b) (ChernSimons.density (h+r) B b)
        (restrictOp _ O) ↔
      (labels (ChernSimons.free ho hB b).odd h t r).localClass
        (restrictOp (ChernSimons.free ho hB b) (ghostCharge (h+r) b O)) = 0 := by
  have hc : 0 < r+s := by omega
  have h1 := chernSimons (by omega) ho hB hsymm hi b
  rw [consistent_iff hc h1.compatible h1.homogeneous (restrictOp_homogeneous _ hO) (.inl hs),
    and_iff_right h1, bulkCharge_restrict, evolution_ghosts ho hB hsymm hi b hc h1.homogeneous]

/-- **Local operators in a theory of Chern–Simons type.** Let there be at least two topological
directions normal to the defect. An even operator `O` in the jets of the fields `c^a` at a point, or
such a density on a defect `ℝ^t` with `t` even, defines a theory if and only if `𝒬 O = 0`, where
`𝒬 c = ½ [c, c]`. (With fields `c^a` without derivatives `O` is an interaction on the point, but not
a local operator of the gauge theory.) -/
theorem chernSimons_point {t : ℕ} (ht : Even t) (ho : Odd (0+r+(t+s)))
    {O : Alg (fun _ : α => true) (0+r)} (hO : Homogeneous (fun _ : α => true) 0 O) :
    Oriented.Consistent (ChernSimons.free ho hB b) (ChernSimons.density (0+r) B b)
        (restrictOp _ O) ↔ ghostCharge (0+r) b O = 0 := by
  have hc : 0 < r+s := by omega
  have h1 := chernSimons (by omega) ho hB hsymm hi b
  rw [consistent_point ht hc h1.compatible h1.homogeneous
    (hO.congr (by rw [pow_zero, zero_add, ht.neg_one_pow])) (.inl hs), and_iff_right h1,
    evolution_ghosts ho hB hsymm hi b hc h1.homogeneous]

/-- **Two-forms of the ghosts in a theory of Chern–Simons type**, as in `gauge_twoForm`. Let there
be at least two topological directions normal to the defect. On a defect of even dimension, for
example at a point, `½ ∑ ω(b_p, b_q) c^p c^q` defines a theory if and only if the antisymmetric form
`ω` is a cocycle of `L`. -/
theorem chernSimons_twoForm (hp : Even (h+t)) {ω : LinearMap.BilinForm ℂ L}
    (hω : ∀ x y, ω x y = -ω y x) :
    Oriented.Consistent (ChernSimons.free ho hB b) (ChernSimons.density (h+r) B b)
        (restrictOp _ ((2 : ℂ)⁻¹ • ∑ p, ∑ q, ω (b p) (b q) •
          (ChernSimons.ghost (h+r) p * ChernSimons.ghost (h+r) q))) ↔
      ∀ x y z, ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0 :=
  (chernSimons_ghosts ho hB hsymm hi b).twoForm_iff (by omega)
    (chernSimons (by omega) ho hB hsymm hi b) hp hω (.inl hs)

/-- **Characters in a theory of Chern–Simons type**, as in `gauge_character`. Let there be at least
two topological directions normal to the defect. On a defect of odd dimension, for example a line,
`λ(c)` defines a theory if and only if `λ` vanishes on `[L, L]`. -/
theorem chernSimons_character (hp : Odd (h+t)) (l : L →ₗ[ℂ] ℂ) :
    Oriented.Consistent (ChernSimons.free ho hB b) (ChernSimons.density (h+r) B b)
        (restrictOp _ (∑ a, l (b a) • ChernSimons.ghost (h+r) a)) ↔ ∀ x y : L, l ⁅x, y⁆ = 0 :=
  (chernSimons_ghosts ho hB hsymm hi b).linear_iff (by omega)
    (chernSimons (by omega) ho hB hsymm hi b) hp l (.inl hs)

/-- **The cubic form in a theory of Chern–Simons type**, as in `gauge_threeForm`. Let there be at
least two topological directions normal to the defect. On a defect of odd dimension `B'(c, [c, c])`
defines a theory for every invariant form `B'` on `L`. -/
theorem chernSimons_threeForm (hp : Odd (h+t)) {B' : LinearMap.BilinForm ℂ L}
    (hi' : ∀ x y z, B' ⁅x, y⁆ z = B' x ⁅y, z⁆) :
    Oriented.Consistent (ChernSimons.free ho hB b) (ChernSimons.density (h+r) B b)
      (restrictOp _ (form b B' (ChernSimons.ghost (h+r))
        (GaugeTheory.bracket b b (ChernSimons.ghost (h+r)) (ChernSimons.ghost (h+r))))) :=
  (chernSimons_ghosts ho hB hsymm hi b).threeForm (by omega)
    (chernSimons (by omega) ho hB hsymm hi b) hp hi' (.inl hs)

end ChernSimons

end LocalOperator

end HTProof.Pairing.Examples
end
